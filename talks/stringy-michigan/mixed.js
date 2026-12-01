import { typeset, motion } from '../../manim/slide-utils.js';

const red = '#b8202f';
const ease = t => t * t * (3 - 2 * t);
const items = {
  cPure: String.raw`For smooth projective $X$, each $H^k(X)$ is <em>pure</em> of <em>weight</em> $k$:`,
  pure: String.raw`$H^k(X)=\bigoplus_{p+q=k}H^{p,q}$`,
  cMixed: String.raw`For any variety $U$ (Deligne), $H^k_c(U)$ is <em>mixed</em>: a weight filtration with pure graded pieces.`,
  filtration: String.raw`$W_0\subseteq W_1\subseteq\cdots\subseteq W_k=H^k_c(U)$`,
  graded: String.raw`$\operatorname{Gr}^W_m=W_m/W_{m-1}\text{ is pure of weight }m$`,
  cExample: String.raw`Example: $\mathbb P^1=\mathbb C^*\sqcup\{0,\infty\}$ gives an exact sequence of mixed Hodge structures.`,
  zero: '$0$', point: String.raw`$H^0(\mathbb P^1)$`, ends: String.raw`$H^0(\{0,\infty\})$`, first: String.raw`$H^1_c(\mathbb C^*)$`, line: String.raw`$H^1(\mathbb P^1)$`,
  tPoint: String.raw`$\mathbb Q$`, tEnds: String.raw`$\mathbb Q^2$`, tFirst: String.raw`$\mathbb Q$`, tLine: '$0$',
  cType: String.raw`Everything here has type $(0,0)$, so $H^1_c(\mathbb C^*)$ has weight $0$, not $1$.`,
  cTable: String.raw`The compactly supported cohomology of $\mathbb C^*$:`,
  isFirst: '$=$', typeFirst: String.raw`$\text{of type }(0,0)$`,
  second: String.raw`$H^2_c(\mathbb C^*)$`, isSecond: String.raw`$\cong$`, top: String.raw`$H^2(\mathbb P^1)$`, typeSecond: String.raw`$\text{of type }(1,1)$`,
  definition: String.raw`$h_c^{p,q}(U)=\sum_k(-1)^{p+q+k}\,h^{p,q}(H^k_c(U))$`,
  hFirst: String.raw`$h_c^{0,0}(\mathbb C^*)$`, eFirst: '$=$', sFirst: '$(-1)^{0+0+1}$', dFirst: String.raw`$\cdot\,1$`, rFirst: '$=$', vFirst: '$-1$',
  hSecond: String.raw`$h_c^{1,1}(\mathbb C^*)$`, eSecond: '$=$', sSecond: '$(-1)^{1+1+2}$', dSecond: String.raw`$\cdot\,1$`, rSecond: '$=$', vSecond: '$1$',
  series: String.raw`$E(U)=\sum_{p,q}(-1)^{p+q}h_c^{p,q}(U)\,u^pv^q$`,
  name: String.raw`$E(\mathbb C^*)$`, equals: '$=$', plus: '$+$', monomial: String.raw`$\cdot\,uv$`, result: '$=uv-1$',
  cEnd: String.raw`Pure: only $k=p+q$ contributes, so $h_c^{p,q}\geq0$. Mixed: terms cancel, and $h_c^{p,q}$ can be negative.`
};
for (let i = 0; i < 4; i++) items['arrow' + i] = String.raw`$\longrightarrow$`;
const sequence = ['zero', 'arrow0', 'point', 'arrow1', 'ends', 'arrow2', 'first', 'arrow3', 'line'];
const types = { tPoint: 'point', tEnds: 'ends', tFirst: 'first', tLine: 'line' };
const table = [[80, ['first', 'isFirst', 'tFirst', 'typeFirst']], [130, ['second', 'isSecond', 'top', 'typeSecond']]];
const sums = [[265, ['hFirst', 'eFirst', 'sFirst', 'dFirst', 'rFirst', 'vFirst']], [315, ['hSecond', 'eSecond', 'sSecond', 'dSecond', 'rSecond', 'vSecond']]];
const short = [[265, ['hFirst', 'eFirst', 'vFirst']], [315, ['hSecond', 'eSecond', 'vSecond']]];
const steps = [
  [[25, ['cPure']], [80, ['pure']]],
  [[25, ['cPure']], [80, ['pure']], [150, ['cMixed']], [225, ['filtration', 'graded'], 60]],
  [[25, ['cExample']], [90, sequence]],
  [[25, ['cExample']], [90, sequence], [140, types], [200, ['cType']]],
  [[25, ['cTable']], ...table],
  [[25, ['cTable']], ...table, [200, ['definition']]],
  [[25, ['cTable']], ...table, [200, ['definition']], ...sums],
  [[25, ['cTable']], ...table, [200, ['definition']], ...short, [385, ['series']]],
  [[60, ['definition']], [135, ['series']], [215, ['name', 'equals', 'vFirst', 'plus', 'vSecond', 'monomial']]],
  [[60, ['definition']], [135, ['series']], [215, ['name', 'equals', 'vFirst', 'plus', 'vSecond', 'monomial', 'result']], [295, ['cEnd']]]
];
const markup = text => text.replace(/\$(.+?)\$/g, '<span data-math="$1"></span>');

export function createMixed(slide) {
  const body = document.createElement('div');
  body.style.cssText = 'position:absolute;left:47px;top:139px;width:866px;height:553px;color:#000';
  slide.append(body);
  const nodes = {};
  for (const [key, text] of Object.entries(items)) {
    const node = document.createElement('div');
    node.style.cssText = 'position:absolute;left:0;top:0;' + (key[0] === 'c' ? 'width:866px' : 'white-space:nowrap') + (key === 'tFirst' || key === 'vFirst' ? ';color:' + red : '');
    node.innerHTML = markup(text);
    body.append(node);
    nodes[key] = node;
  }
  typeset(body);
  const arrange = rows => {
    const layout = {};
    const put = (key, x, y) => { layout[key] = [x, y - nodes[key].offsetHeight / 2]; };
    for (const [y, keys, gap = 10] of rows) {
      if (!Array.isArray(keys)) {
        for (const [key, target] of Object.entries(keys)) put(key, layout[target][0] + (nodes[target].offsetWidth - nodes[key].offsetWidth) / 2, y);
        continue;
      }
      let x = keys[0][0] === 'c' ? 0 : (866 - keys.reduce((sum, key) => sum + nodes[key].offsetWidth + gap, -gap)) / 2;
      for (const key of keys) { put(key, x, y); x += nodes[key].offsetWidth + gap; }
    }
    return layout;
  };
  const place = (key, [x, y], opacity) => {
    nodes[key].style.transform = 'translate(' + x + 'px,' + y + 'px)';
    nodes[key].style.opacity = String(opacity);
    nodes[key].style.visibility = opacity > 0 ? 'visible' : 'hidden';
  };
  const show = layout => Object.keys(nodes).forEach(key => place(key, layout[key] || [0, 0], layout[key] ? 1 : 0));
  const timeline = motion();
  let step = -1, revision = 0, disposed = false;
  return {
    animated: true,
    async play(next = 0) {
      if (disposed) return;
      const before = steps[step] && arrange(steps[step]), after = arrange(steps[next]), token = ++revision, animate = next === step + 1 && before;
      timeline.cancel();
      step = next;
      const run = async (seconds, update) => await timeline.run(seconds, t => update(ease(t))) && !disposed && token === revision;
      if (animate) {
        show(before);
        const keys = Object.keys(nodes).filter(key => before[key] || after[key]);
        const leaving = keys.filter(key => !after[key]), moving = keys.filter(key => before[key] && after[key]), entering = keys.filter(key => !before[key]);
        if (leaving.length && !await run(.3, t => leaving.forEach(key => place(key, before[key], 1 - t)))) return;
        if (moving.some(key => before[key].some((value, i) => value !== after[key][i])) && !await run(.9, t => moving.forEach(key => place(key, before[key].map((value, i) => value + (after[key][i] - value) * t), 1)))) return;
        if (entering.length && !await run(.4, t => entering.forEach(key => place(key, after[key], t)))) return;
      }
      show(after);
    },
    dispose() { disposed = true; revision++; timeline.dispose(); body.remove(); }
  };
}
