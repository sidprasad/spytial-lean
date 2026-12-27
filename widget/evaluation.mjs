// Run from the repository root after lake build Demos. Read the widget attached to
// each inspection in its actual proof context. No copied data or source rewriting.
import assert from 'node:assert/strict';
import fs from 'node:fs';
import { runCase } from 'spytial-core/conformance';
import { prepareDiagram } from './dist/diagramLayout.js';
import { leanDocument } from '../render/infoview-test.mjs';

const out = '.lake/evaluation';
const report = [];
const sorted = xs => [...xs].sort();

// These fixtures have unique keys, labels or goal names within each diagram.
// Normalize the fresh ID of the sole anonymous goal. Never join across inspections.
function label(n) {
  const key = n.attributes.key?.[0] ?? n.attributes.goal?.[0] ?? n.label;
  return key.replace(/^"|"$/g, '').replace(/^\?m\.\d+$/, '?original');
}

function check(name, props, test) {
  if (test === 'conflict') {
    assert.ok(props.diagnosis && !props.dataInstance, name + ' expected a contradiction');
    return { name, diagnosis: true };
  }
  const { layout, diagnostic } = prepareDiagram(props);
  assert.equal(diagnostic, undefined, JSON.stringify(diagnostic));
  const { nodes, edges, groups } = layout;
  const byLabel = new Map(nodes.map(n => [label(n), n]));
  assert.equal(byLabel.size, nodes.length, name + ' has ambiguous test labels');
  const assertions = [];
  const id = s => {
    assert.ok(byLabel.has(s), name + ' missing node ' + s);
    return byLabel.get(s).id;
  };
  const expect = {
    // Check the complete directed edge set and its endpoints, including isolates.
    graph(expected, isolates = []) {
      assert.deepEqual(sorted(edges.map(e =>
        [label(e.source), e.relationName, label(e.target)].join(' '))), sorted(expected), name);
      const vertices = new Set(isolates);
      for (const edge of expected) {
        const [s, , t] = edge.split(' ');
        vertices.add(s);
        vertices.add(t);
      }
      assert.deepEqual(sorted(byLabel.keys()), sorted(vertices), name);
    },
    fill(color, names) {
      assert.deepEqual(sorted(nodes.filter(n => n.fillColor === color).map(label)), sorted(names), name);
    },
    groups(expected) {
      const canonical = sets => sorted(sets.map(set => sorted(set).join(' ')));
      assert.deepEqual(canonical(groups.map(g => g.nodeIds)),
        canonical(expected.map(g => g.map(id))), name);
    },
    // Ask Core for entailment, independent of the force simulation.
    must(direction, s, t) {
      assertions.push({ query: 'must.' + direction + '(' + id(s) + ')', contains: [id(t)],
        because: t + ' ' + direction + ' ' + s });
    },
    node: s => byLabel.get(s),
    style(relation, style) {
      const matches = edges.filter(e => e.relationName === relation);
      assert.ok(matches.length && matches.every(e => e.style === style), name + ' ' + relation);
    },
  };
  test(expect);
  const result = runCase({ name, datum: props.dataInstance, spec: props.cndSpec, assertions });
  assert.ok(result.ok, JSON.stringify(result, null, 2));
  assert.deepEqual(result.warnings, [], name);
  const dir = out + '/cases/' + name;
  fs.mkdirSync(dir, { recursive: true });
  fs.writeFileSync(dir + '/props.json', JSON.stringify(props, null, 2) + '\n');
  const spec = JSON.parse(props.cndSpec);
  return { name, nodes: nodes.length, edges: edges.length, groups: groups.length,
    constraints: spec.constraints?.length ?? 0, directives: spec.directives?.length ?? 0 };
}

async function evaluate(module, tests) {
  const file = 'Demos/' + module + '.lean';
  const text = fs.readFileSync(file, 'utf8');
  const sites = text.split('\n').flatMap((s, i) =>
    /^\s*(?:· )?(?:#?spytial\s|spytial_mvars\b)/.test(s) ? [i] : []);
  assert.equal(sites.length, tests.length, file + ' inspection count');
  const doc = await leanDocument(file, text);
  try {
    for (const [i, line] of sites.entries()) {
      const widgets = await doc.widgets(line);
      assert.equal(widgets.length, 1, file + ':' + (line + 1) + ' expected one Spytial widget');
      const name = module + '-' + (i + 1);
      report.push({ ...check(name, widgets[0].props, tests[i]), line: line + 1 });
    }
  } finally { await doc.shutdown(); }
}

const arc = pairs => pairs.map(([a, b]) => a + ' arc ' + b);
const chain = (xs, op) => [...xs].slice(1).map((t, i) => xs[i] + ' ' + op + ' ' + t);
const tree = (rows, extra) => check => {
  check.graph(rows);
  for (const row of rows) {
    const [root, side, child] = row.split(' ');
    check.must('below', root, child);
    check.must(side === 'l' ? 'leftOf' : 'rightOf', root, child);
  }
  extra?.(check);
};
const openSubtree = tree(['x l k', 'x r y', 'k l l', 'k r r', 'y l b', 'y r c'], check => {
  check.fill('#f1f5f9', ['k']);
  check.fill('#fee2e2', ['x', 'y']);
});
await evaluate('RedBlackProofWidgets', [
  tree(['x l a', 'x r y', 'y l b', 'y r c']),
  tree(['y l x', 'y r z', 'x l a', 'x r b', 'z l c', 'z r d']),
  openSubtree, openSubtree,
  tree(['30 l 10', '30 r d', '10 l a', '10 r 20', '20 l b', '20 r c'],
    check => assert.deepEqual(check.node('a').attributes.rootColor, ['black'])),
  tree(['30 l 10', '30 r d', '10 l k', '10 r 20', '20 l b', '20 r c', 'k l l', 'k r r']),
  'conflict',
]);

const witness = m => check => {
  check.graph(chain(['A', m, 'B'], 'Subset'));
  check.groups([['A'], ['A', m], ['A', m, 'B']]);
};
await evaluate('VennProofWidgets', [
  check => {
    check.graph(['R Subset S', 'S Subset U', 'T Subset U']);
    check.groups([['R'], ['R', 'S'], ['T'], ['R', 'S', 'T', 'U']]);
  },
  witness('¿M?'), witness('M'),
  check => check.graph([], ['A', '¿M?']),
  check => check.graph(['A Subset ¿M?', '¿M₂? Subset B']),
]);

const dynkin = (spine, leaf) => check => {
  const bonds = chain(spine, 'link');
  if (leaf) {
    bonds.push('3 link ' + leaf);
    check.must('below', '3', leaf);
  }
  for (let i = 1; i < spine.length; i++) check.must('rightOf', spine[i - 1], spine[i]);
  check.graph([...bonds, ...bonds.map(b => b.split(' ').reverse().join(' '))]);
};
await evaluate('DynkinProofWidgets', [
  dynkin('0234567', '1'), dynkin('0234517', '6'), dynkin('01234567'),
]);

const basic = arc(['bc', 'de', 'ef', 'fd']);
const components = cut => check => {
  check.graph(cut ? basic.slice(0, -1) : basic, ['a']);
  check.fill('#fef3c7', ['a']);
  check.fill('#ccfbf1', cut ? [] : ['d', 'e', 'f']);
};
const ten = [...'0123456789'];
await evaluate('GraphBasicProofWidgets', [
  check => check.graph(basic, ['a']), components(false), components(true),
  check => check.graph(arc(ten.flatMap(a => ten.filter(b => b !== a).map(b => [a, b])))),
]);
const diamond = groups => check => {
  check.graph(arc(['ab', 'ac', 'bd', 'cd']));
  check.groups(groups);
  check.fill('#d62728', ['a']);
  check.fill('#1f77b4', ['b']);
  check.fill('#2ca02c', ['c']);
  check.fill('#d3d3d3', ['d']);
};
await evaluate('GraphvizProofWidgets', [diamond([['b'], ['c']]), diamond([['b', 'c']])]);

await evaluate('ExprGraphProofWidgets', [
  check => check.graph(arc([
    ['Int', 'Int.instDiv'], ['Int', 'instNatCastInt'], ['Prod', 'Prod.mk'],
    ['Prod.mk', 'Prod'], ['Prod.mk', 'Prod.mk'],
    ...['a', 'b', 'instMulNat', 'Nat.cast', 'instAddNat', 'instNatCastInt'].map(b => ['Nat', b]),
  ]), ['instHDiv', 'HMul.hMul', 'HDiv.hDiv', 'instHAdd', 'HAdd.hAdd', 'instHMul']),
]);
await evaluate('MVarGraphProofWidgets', [
  check => {
    check.graph(['?w assignment ?original', '?h assignment ?original', '?w inType ?h']);
    check.must('rightOf', '?w', '?h');
    check.style('inType', 'dashed');
  },
  check => check.graph(['?h assignment ?original']),
]);
const incidence = ['a onLine L', 'c onLine L', 'b onLine M', 'c onLine M'];
await evaluate('EuclideanProofWidgets', [
  check => check.graph(incidence), check => check.graph([...incidence, 'b onLine L']),
]);

const pairing = (u, v) => check => {
  check.graph(['u F v', 'u Path ' + u, 'v Path ' + v]);
  check.must('rightOf', 'u', 'v');
  check.style('Path', 'dashed');
  check.must('below', 'u', u);
  check.must('below', 'v', v);
};
await evaluate('Kruskal', [check => check.graph(['u F v']), pairing('x', 'y'), pairing('y', 'x')]);

const square = ['y₁ g₁ y₂', 'y₂ g₂ y₃', 'x₃ i₃ y₃', 'x₂ f₂ x₃', 'x₂ i₂ y₂', 'x₁ f₁ x₂', 'x₁ i₁ y₁'];
await evaluate('Pullback', [3, 5, 7].map(n => check => {
  const rows = square.slice(0, n);
  check.graph(rows);
  for (const row of rows) {
    const [x, f, y] = row.split(' ');
    check.must(f.startsWith('i') ? 'below' : 'rightOf', x, y);
  }
}));
await evaluate('InformationFlow', [false, true].map(confined => check => {
  check.graph(["s p s'", "t q t'", 's LowEq t', ...(confined ? ["s LowEq s'", "t LowEq t'"] : [])]);
  check.style('LowEq', 'dashed');
  check.must('rightOf', 's', 't');
  check.must('rightOf', "s'", "t'");
  check.must('below', 's', "s'");
  check.must('below', 't', "t'");
}));

fs.writeFileSync(out + '/summary.json', JSON.stringify(report, null, 2) + '\n');
console.table(report);
console.log(report.length + ' inspections checked. Results in ' + out);
