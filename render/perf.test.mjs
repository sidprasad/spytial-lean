import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { test } from 'node:test';
import { csv, leanFiles, sampleOf, summarize } from './perf.mjs';

function temporaryDirectory(t) {
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'spytial-perf-test-'));
  t.after(() => fs.rmSync(dir, { recursive: true, force: true }));
  return dir;
}

test('directory discovery skips build inputs and deduplicates overlapping paths', t => {
  const dir = temporaryDirectory(t);
  for (const name of ['B.lean', 'src/A.lean', '.lake/C.lean', 'node_modules/D.lean', 'note.md']) {
    const file = path.join(dir, name);
    fs.mkdirSync(path.dirname(file), { recursive: true });
    fs.writeFileSync(file, '');
  }
  const relative = path.relative(process.cwd(), dir);
  assert.deepEqual(leanFiles([dir, path.join(relative, 'B.lean')]),
    [path.join(relative, 'B.lean'), path.join(relative, 'src/A.lean')]);
});

test('samples convert Lean counters and distinguish missing diagrams from empty ones', () => {
  const props = { diagnosis: { term: 'α' } };
  const counter = { ns: 1_250_000, rawHeartbeats: 2_500 };
  const s = sampleOf({ ...counter, props }, 'A.lean', 1);
  assert.equal(s.leanMs, 1.25);
  assert.equal(s.heartbeats, 2.5);
  assert.equal(s.payloadBytes, Buffer.byteLength(JSON.stringify(props)));
  assert.deepEqual([s.diagnosis, s.atoms, s.relations, s.tuples], [true, null, null, null]);
  const dataInstance = { atoms: [], relations: [] };
  const empty = sampleOf({ ...counter, props: { dataInstance } }, 'A.lean', 1);
  assert.deepEqual([empty.diagnosis, empty.atoms, empty.relations, empty.tuples], [false, 0, 0, 0]);
});

test('summaries separate per-run totals from individual samples and group by column', () => {
  const samples = Array.from({ length: 20 }, (_, i) => ({
    file: 'A.lean', line: 2, column: i % 2 + 1, kind: 'term', run: Math.floor(i / 2) + 1,
    leanMs: i + 1, layoutMs: i % 2 ? null : 10,
  }));
  const s = summarize(samples, 10);
  assert.equal(s.sites, 2);
  assert.equal(s.medianRunSumMs, 21);
  assert.equal(s.medianLeanMs, 10.5);
  assert.equal(s.p95LeanMs, 19);
  assert.equal(s.medianLayoutMs, 10);
});

test('layout diagnostics keep their Lean times and have no browser timing', () => {
  const s = summarize([
    { run: 1, leanMs: 30, layoutMs: 17, layoutStatus: 'ok' },
    { run: 1, leanMs: 10, layoutMs: null, layoutStatus: 'diagnostic' },
    { run: 1, leanMs: 20, layoutMs: null, diagnosis: true, layoutStatus: 'diagnosis' },
  ], 1);
  assert.equal(s.medianRunSumMs, 60);
  assert.deepEqual([s.layouts, s.layoutDiagnostics, s.diagnoses], [1, 1, 1]);
  assert.equal(s.medianLayoutMs, 17);
  assert.equal(s.p95LayoutMs, 17);
  assert.equal(summarize([], 1).medianRunSumMs, null);
});

test('CSV quotes unusual paths and leaves unavailable measurements blank', () => {
  assert.equal(csv([{ file: 'a,"b".lean', layoutMs: null }]), 'file,layoutMs\n"a,""b"".lean",');
});

test('CLI measures each site per run without leaking widget data or disturbing #guard_msgs', t => {
  const dir = temporaryDirectory(t);
  const file = path.join(dir, 'Example.lean');
  fs.writeFileSync(path.join(dir, 'Helper.lean'), 'example : True := by trivial\n');
  fs.writeFileSync(file, `import SpytialLean
#spytial ["private label"]
#guard_msgs in
example : True := by
  spytial [1, 2]
  spytial.proof True.intro
  trivial
def sample : List Nat :=
  spytial [3, 4]
#spytial.proof True.intro
#eval "unrelated Lean message"
`);
  const stdout = execFileSync(process.execPath,
    ['render/perf.mjs', dir, '--runs', '2', '--format', 'json'], { encoding: 'utf8' });
  const report = JSON.parse(stdout);
  assert.doesNotMatch(stdout, /private label|unrelated Lean message|"props"|"dataInstance"/);
  assert.equal(report.summary.sites, 5);
  assert.equal(report.samples.length, 10);
  assert.equal(report.files[0].bySite.length, 5);
  assert.ok(report.files[0].bySite.every(s => s.samples === 2));
  assert.equal(report.files[1].samples, 0);
  assert.equal(report.files[1].medianLeanMs, null);
  for (const run of [1, 2]) {
    const rows = report.samples.filter(s => s.run === run);
    assert.deepEqual(rows.map(s => [s.kind, s.line, s.column]), [
      ['command', 2, 1], ['tactic', 5, 3], ['proof-tactic', 6, 3], ['term', 9, 3], ['proof', 10, 1],
    ]);
    for (const s of rows) {
      assert.ok(s.leanMs >= 0 && s.heartbeats > 0 && s.payloadBytes > 0);
      assert.ok(s.atoms > 0 && s.relations > 0 && s.tuples > 0);
    }
  }
});
