// Run from the project root. See docs/performance.md for the measurement boundaries.
import { spawnSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { parseArgs } from 'node:util';

const usage = `Usage: node render/perf.mjs [options] FILE_OR_DIRECTORY ...

Measure Spytial inspections in Lean files. Directories are searched recursively.
  -n, --runs N          Elaborate each file N times (default 1)
  -f, --format FORMAT   table (default), json, or csv on stdout
      --sites           Include individual sites in a multi-file table
      --browser         Also time each diagram in headless Chromium
  -h, --help            Show this help

Examples:
  node render/perf.mjs Demos/UnionFind.lean
  node render/perf.mjs Demos --runs 3 --format json > perf.json`;

export function leanFiles(paths) {
  const files = new Set();
  function visit(name) {
    const stat = fs.statSync(name);
    if (stat.isDirectory()) {
      for (const entry of fs.readdirSync(name, { withFileTypes: true })) {
        if (entry.name.startsWith('.') || entry.name === 'node_modules') continue;
        if (entry.isDirectory() || (entry.isFile() && entry.name.endsWith('.lean'))) {
          visit(path.join(name, entry.name));
        }
      }
    } else if (name.endsWith('.lean') && stat.isFile()) {
      files.add(path.relative(process.cwd(), name));
    } else throw new Error(`Expected a Lean file or directory: ${name}`);
  }
  paths.forEach(visit);
  if (!files.size) throw new Error('No Lean files found.');
  return [...files].sort();
}

// Keep stdout available for the report, even for demos that print large #spytial.datum messages.
function elaborate(file, output) {
  // A suite can include helper modules that don't import Spytial.
  const result = spawnSync('lake', ['-q', 'lean', path.resolve(file), '--',
    '--json', `-Dweak.spytial.perf.output=${output}`], {
    encoding: 'utf8', stdio: ['ignore', 'pipe', 'inherit'], maxBuffer: 64 * 1024 * 1024,
  });
  if (result.error) throw result.error;
  for (const line of result.stdout.split('\n').filter(Boolean)) {
    let msg;
    try { msg = JSON.parse(line); } catch { console.error(line); continue; }
    if (msg?.severity !== 'information') {
      if (!msg?.pos) console.error(line);
      else console.error(`${file}:${msg.pos.line}:${msg.pos.column+1}: ${msg.severity}: ${msg.data}`);
    }
  }
  if (result.status !== 0) throw new Error(`Lean failed on ${file}`);
}

export function sampleOf({ kind, line, column, ns, rawHeartbeats, props }, file, run) {
  const data = props.dataInstance;
  return {
    file, run, line, column, kind, diagnosis: Boolean(props.diagnosis),
    leanMs: ns / 1e6, heartbeats: rawHeartbeats / 1000,
    atoms: data?.atoms.length ?? null, relations: data?.relations.length ?? null,
    tuples: data?.relations.reduce((n, r) => n + r.tuples.length, 0) ?? null,
    payloadBytes: Buffer.byteLength(JSON.stringify(props)),
  };
}

const numeric = (a, b) => a - b;
const p95 = sorted => sorted[Math.ceil(sorted.length * 0.95) - 1] ?? null;

function median(sorted) {
  if (!sorted.length) return null;
  const mid = Math.floor(sorted.length / 2);
  return sorted.length % 2 ? sorted[mid] : (sorted[mid - 1] + sorted[mid]) / 2;
}

const location = s => `${s.line ?? '?'}:${s.column ?? '?'} ${s.kind}`;
const siteOf = s => `${s.file}:${location(s)}`;

export function summarize(samples, runs) {
  const totals = Array(runs).fill(0);
  for (const s of samples) totals[s.run - 1] += s.leanMs;
  const values = key => samples.map(s => s[key]).filter(x => x != null).sort(numeric);
  const times = values('leanMs');
  const layouts = values('layoutMs');
  return {
    sites: new Set(samples.map(siteOf)).size, samples: samples.length,
    medianRunSumMs: samples.length ? median(totals.sort(numeric)) : null,
    medianLeanMs: median(times), p95LeanMs: p95(times),
    medianHeartbeats: median(values('heartbeats')), medianAtoms: median(values('atoms')),
    medianTuples: median(values('tuples')), medianPayloadBytes: median(values('payloadBytes')),
    medianLayoutMs: median(layouts), p95LayoutMs: p95(layouts),
    layouts: layouts.length,
    diagnoses: samples.filter(s => s.diagnosis).length,
    layoutDiagnostics: samples.filter(s => s.layoutStatus === 'diagnostic').length,
  };
}

function fileSummary(file, samples, runs) {
  const bySite = [];
  for (const group of Map.groupBy(samples, location).values()) {
    const { line, column, kind } = group[0];
    bySite.push({ line, column, kind, ...summarize(group, runs) });
  }
  return { file, ...summarize(samples, runs), bySite };
}

export function csv(samples) {
  const keys = Object.keys(samples[0]);
  const cell = x => {
    const value = String(x ?? '');
    return /[",\r\n]/.test(value) ? '"' + value.replaceAll('"', '""') + '"' : value;
  };
  return [keys.join(','), ...samples.map(s => keys.map(k => cell(s[k])).join(','))].join('\n');
}

function table(report, showSites) {
  const { runs, browser, files, summary } = report;
  const rows = [['File', 'Sites', 'Samples', 'ms/run', 'p50 ms', 'p95 ms', 'HB', 'Atoms', 'Tuples',
    'Bytes', ...(browser ? ['Layouts', 'Layout ms'] : [])]];
  const fmt = (n, digits) => n == null ? '—' : digits == null ? String(n) : n.toFixed(digits);
  function add(label, s) {
    rows.push([label, String(s.sites), String(s.samples), fmt(s.medianRunSumMs, 2),
      fmt(s.medianLeanMs, 2), fmt(s.p95LeanMs, 2), fmt(s.medianHeartbeats, 1),
      fmt(s.medianAtoms), fmt(s.medianTuples), fmt(s.medianPayloadBytes),
      ...(browser ? [String(s.layouts), fmt(s.medianLayoutMs, 2)] : [])]);
  }
  for (const { file, ...stats } of files) {
    add(file, stats);
    if (showSites || files.length === 1) {
      for (const site of stats.bySite) add('  ' + location(site), site);
    }
  }
  if (files.length > 1) add('All files', summary);
  const widths = rows[0].map((_, i) => Math.max(...rows.map(r => r[i].length)));
  return [`Spytial inspections • ${runs} run${runs === 1 ? '' : 's'} per file • ms/run sums inspection times`,
    ...rows.map(row => row.map((x, i) => i ? x.padStart(widths[i]) : x.padEnd(widths[i])).join('  ')),
    'HB = Lean heartbeats. Size, heartbeat, layout and per-run totals are medians.'].join('\n');
}

async function collect(files, runs, browser) {
  const temp = fs.mkdtempSync(path.join(os.tmpdir(), 'spytial-perf-'));
  const samples = [];
  let renderer;
  try {
    if (browser) {
      const build = spawnSync('lake', ['-q', 'build', 'renderHarnessJs'], { stdio: ['ignore', 2, 2] });
      if (build.error) throw build.error;
      if (build.status !== 0) throw new Error('Cannot build renderHarnessJs');
      renderer = await (await import('./perf-browser.mjs')).launchRenderer();
    }
    for (let run = 1; run <= runs; run++) {
      for (const file of files) {
        console.error(`[${run}/${runs}] ${file}`);
        const output = path.join(temp, 'inspections.jsonl');
        fs.writeFileSync(output, '');
        elaborate(file, output);
        const rows = fs.readFileSync(output, 'utf8').split('\n').filter(Boolean).map(s => JSON.parse(s));
        rows.sort((a, b) => a.line - b.line || a.column - b.column);
        for (const row of rows) {
          const sample = sampleOf(row, file, run);
          if (renderer) {
            try { Object.assign(sample, await renderer.measure(row.props)); }
            catch (err) { throw new Error(`${siteOf(sample)}: ${err.message}`); }
            if (sample.layoutStatus === 'diagnostic') {
              console.error(`${siteOf(sample)}: widget reported a layout diagnostic, omitting layout time`);
            }
          }
          samples.push(sample);
        }
      }
    }
  } finally {
    fs.rmSync(temp, { recursive: true, force: true });
    await renderer?.close();
  }
  if (!samples.length) throw new Error('No completed Spytial inspections found.');
  return samples;
}

async function main() {
  const { values, positionals } = parseArgs({ allowPositionals: true, options: {
    runs: { type: 'string', short: 'n', default: '1' },
    format: { type: 'string', short: 'f', default: 'table' },
    sites: { type: 'boolean' }, browser: { type: 'boolean', default: false },
    help: { type: 'boolean', short: 'h' },
  } });
  if (values.help) return console.log(usage);
  if (!positionals.length) throw new Error(usage);
  const runs = Number(values.runs);
  if (!Number.isSafeInteger(runs) || runs <= 0) throw new Error('--runs must be a positive integer');
  if (!['table', 'json', 'csv'].includes(values.format)) throw new Error('Unknown --format');
  const files = leanFiles(positionals);
  const samples = await collect(files, runs, values.browser);
  if (values.format === 'csv') return console.log(csv(samples));
  const byFile = Map.groupBy(samples, s => s.file);
  const report = {
    runs, browser: values.browser, platform: process.platform, arch: process.arch,
    lean: fs.readFileSync('lean-toolchain', 'utf8').trim(),
    summary: summarize(samples, runs),
    files: files.map(file => fileSummary(file, byFile.get(file) ?? [], runs)),
    samples,
  };
  console.log(values.format === 'json' ? JSON.stringify(report, null, 2) : table(report, values.sites));
}

if (import.meta.main) main().catch(err => { console.error(err.message); process.exitCode = 1; });
