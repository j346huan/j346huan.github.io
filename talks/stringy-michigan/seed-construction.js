import { svg, mathAt, typeset, motion } from '../../manim/slide-utils.js';
import { createSeedConstructionDiagram } from '../../manim/seed-construction-diagram.js';
import { createSeedConstructionBlades } from '../../manim/seed-construction-blades.js';

const m = latex => '<span data-math="' + latex + '"></span>';
const ease = x => x * x * (3 - 2 * x);
const mix = (a, b, t) => a + (b - a) * t;
const red = '#b8202f';

export function createSeedConstruction(slide) {
  const body = document.createElement('div');
  body.style.cssText = 'position:absolute;left:47px;top:145px;width:866px;height:550px;color:#000;font:23px/1.3 Beamer,serif';
  slide.append(body);
  const geometry = createSeedConstructionDiagram(body), blades = createSeedConstructionBlades(body);
  for (const item of [geometry.node, blades.node]) Object.assign(item.style, { position: 'absolute', left: '0', top: '0' });
  const rows = {};
  function row(key, html, bullet = true, width = 866) {
    const node = document.createElement('div');
    node.style.cssText = 'position:absolute;left:0;top:0;box-sizing:border-box;width:' + width + 'px;' + (bullet ? 'padding-left:24px' : '');
    node.innerHTML = (bullet ? '<span style="position:absolute;left:4px;color:#3333b3">•</span>' : '') + html;
    typeset(node); body.append(node); rows[key] = node;
  }
  row('define', 'Define ' + m('Y') + ' in ' + m('\\mathbb P^5_{[s:t:x_0:\\dots:x_3]}') + ', with ' + m('L=V(x_0,\\dots,x_3)') + '.');
  row('choose', 'Take the cubic hypersurface ' + m('Y=V(sq_0(x)+tq_1(x)+c(x))') + ', where ' + m('q_0,q_1') + ' are quadratic and ' + m('c') + ' is cubic.');
  row('equation', m('Y=V(sq_0(x)+tq_1(x)+c(x))') + '<span data-punctuation>.</span>');
  row('loci', m('C=V(q_0,q_1),\\quad Z=V(q_0,q_1,c)') + '.', false);
  for (const key of ['equation', 'loci']) Object.assign(rows[key].style, { width: 'max-content', whiteSpace: 'nowrap' });
  const punctuation = rows.equation.querySelector('[data-punctuation]');
  row('blowup', 'Blow up ' + m('\\mathbb P^5') + ' along ' + m('L') + ': at each point add a copy of ' + m('\\mathbb P^3') + '.');
  row('resolve', 'This resolves ' + m('Y') + ', which is singular along ' + m('L') + '.');
  row('map', 'To compute discrepancy, consider ' + m('\\operatorname{Bl}_L\\mathbb P^5\\longrightarrow\\mathbb P^3') + '.');
  row('fiber', 'The fiber at each ' + m('x\\in\\mathbb P^3') + ' is a copy of ' + m('\\mathbb P^2') + '.');
  row('restrict', 'Restrict to ' + m('\\operatorname{Bl}_L Y\\longrightarrow\\mathbb P^3') + '.');
  row('vary', 'Fibers vary over ' + m('\\mathbb P^3') + ' at ' + m('C=V(q_0,q_1)') + ' and ' + m('Z=V(q_0,q_1,c)') + '.');
  row('exceptional', 'At ' + m('x\\in C\\setminus Z') + ', get exceptional fiber ' + m('\\mathbb P^1') + '.');
  row('strict', 'At ' + m('x\\in\\mathbb P^3\\setminus C') + ', get strict transform fiber ' + m('\\mathbb P^1') + '.');
  row('special', 'At ' + m('x\\in Z') + ' (12 such points), get special fiber ' + m('\\mathbb P^2') + '.');
  const small = latex => '<span data-math="' + latex + '" data-size="20"></span>';
  row('compute', 'The exceptional divisor is ' + m('\\operatorname{Bl}_C\\mathbb P^3') + ', with ' + m('C') + ' an elliptic quartic, and its discrepancy is ' + m('a=3-2=1') + '.');
  row('numbers', 'With ' + m('w=uv') + ': ' + small('E(\\operatorname{Bl}_LY)=w^4+2w^3+14w^2+2w+1') + ' and ' + small('E(\\operatorname{Bl}_C\\mathbb P^3)=1+2w+2w^2+w^3-w(u+v)') + '.');
  row('fourfold', 'For the 4-fold ' + m('Y') + ', with ' + m('w=uv') + ',<div style="margin:6px 0">' + small('E_{\\mathrm{st}}(Y)=w^4+w^3+13w^2+w+1+\\frac{w^2(u+v)}{1+w}') + '</div>is not a polynomial.', true, 410);
  row('product', 'Take ' + m("Y'=Y\\times\\mathbb P^1") + ': multiplying by ' + m('E(\\mathbb P^1)=1+w') + ' cancels the denominator.', true, 410);
  row('fivefold', small("\\begin{aligned}E_{\\mathrm{st}}(Y')&=w^5+2w^4+14w^3+14w^2+2w+1\\\\&\\quad+u^3v^2+u^2v^3\\end{aligned}") + '<br>is a polynomial with ' + m("h_{\\mathrm{st}}^{3,2}(Y')=h_{\\mathrm{st}}^{2,3}(Y')=-1") + ', coming from ' + m('H^1(C)') + '.', true, 410);
  const plane = svg('svg', { width: 270, height: 210, viewBox: '0 0 270 210' });
  plane.style.cssText = 'position:absolute;left:592px;top:0;overflow:visible';
  const sheet = svg('polygon', { points: '20,150 200,150 250,40 70,40', fill: red, stroke: '#000', 'stroke-width': 1.3 });
  const residual = svg('line', { x1: -80, x2: 80, y1: 0, y2: 0, stroke: red, 'stroke-width': 2.4 });
  plane.append(sheet, svg('line', { x1: 50, y1: 95, x2: 220, y2: 95, stroke: '#000', 'stroke-width': 1.3 }), residual);
  mathAt(plane, '\\text{plane spanned by }L\\text{ and }x', 150, 18, 20);
  mathAt(plane, 'L', 233, 95, 20);
  mathAt(plane, 'Y\\cap\\text{plane}=2L+\\text{line }R_x', 135, 180, 20);
  const residualLabel = mathAt(plane, 'R_x', 224, 54, 20);
  residualLabel.style.color = red;
  body.append(plane);
  const timeline = motion();
  let current, step = -1, revision = 0, disposed = false;
  function pose(next) {
    const state = { geometry: next < 12 ? 1 : 0, blades: next >= 12 ? 1 : 0, geometryStep: Math.min(next, 11), bladeStep: Math.max(0, next - 12), plane: next >= 7 && next <= 10 ? 1 : 0, angle: next === 8 ? 0 : 25, sheet: next === 10 ? 1 : 0 };
    Object.keys(rows).forEach(key => { state[key] = 0; state[key + 'X'] = 0; state[key + 'Y'] = 380; });
    const sequences = [ ['define'], ['define','choose'], ['blowup'], ['blowup','resolve'], ['map'], ['map','fiber'], ['restrict'], ['restrict','vary'], ['exceptional'], ['exceptional','strict'], ['special'], ['compute','numbers'] ];
    if (next < 12) {
      let y = 380;
      if (next >= 2) {
        state.equation = 1; state.equationY = y;
        if (next >= 8) { state.loci = 1; state.lociX = rows.equation.offsetWidth + 9; state.lociY = y; }
        y += Math.max(rows.equation.offsetHeight, next >= 8 ? rows.loci.offsetHeight : 0) + 9;
      }
      for (const key of sequences[next]) { state[key] = 1; state[key + 'Y'] = y; y += rows[key].offsetHeight + 7; }
    } else if (next >= 15) {
      let y = 110;
      for (const key of ['fourfold', ...(next >= 16 ? ['product'] : []), ...(next >= 17 ? ['fivefold'] : [])]) {
        state[key] = 1; state[key + 'X'] = 456; state[key + 'Y'] = y; y += rows[key].offsetHeight + 20;
      }
    }
    return state;
  }
  function paint(value) {
    current = value;
    punctuation.textContent = value.loci > 0 ? ',' : '.';
    geometry.node.style.opacity = String(value.geometry); geometry.node.style.visibility = value.geometry > 0 ? 'visible' : 'hidden';
    blades.node.style.opacity = String(value.blades); blades.node.style.visibility = value.blades > 0 ? 'visible' : 'hidden';
    geometry.set(value.geometryStep); blades.set(value.bladeStep);
    plane.style.opacity = String(value.plane); plane.style.visibility = value.plane > 0 ? 'visible' : 'hidden';
    residual.setAttribute('transform', 'translate(135 95) rotate(' + -value.angle + ')'); residualLabel.style.opacity = String(value.angle / 25);
    sheet.setAttribute('fill-opacity', .22 * value.sheet);
    for (const [key, node] of Object.entries(rows)) {
      node.style.opacity = String(value[key]); node.style.visibility = value[key] > 0 ? 'visible' : 'hidden';
      node.style.transform = 'translate(' + value[key + 'X'] + 'px,' + value[key + 'Y'] + 'px)';
    }
  }
  async function animate(next, run) {
    const target = pose(next);
    const move = async (end, seconds) => {
      const start = { ...current };
      return run(seconds, t => paint(Object.fromEntries(Object.keys(end).map(key => [key, mix(start[key], end[key], ease(t))]))));
    };
    const removing = { ...current };
    Object.keys(rows).forEach(key => { if (!target[key]) removing[key] = 0; });
    if (next === 12) removing.geometry = 0;
    if (!await move(removing, .25)) return;
    const diagram = { ...target };
    Object.keys(rows).forEach(key => { if (!current[key] && target[key]) diagram[key] = 0; });
    if (!await move(diagram, next === 17 ? 2.5 : next === 14 ? 1.5 : next >= 12 ? 1.05 : .75)) return;
    await move(target, .25);
  }
  return {
    animated: true,
    async play(next = 0) {
      if (disposed) return;
      next = Math.max(0, Math.min(17, Number(next) || 0));
      const previous = step, token = ++revision; timeline.cancel(); step = next; slide.dataset.step = String(next);
      const run = async (seconds, update) => await timeline.run(seconds, update) && !disposed && token === revision;
      if (previous >= 0 && next === previous + 1) await animate(next, run); else paint(pose(next));
      if (!disposed && token === revision) paint(pose(next));
    },
    dispose() { disposed = true; revision++; timeline.dispose(); geometry.dispose(); blades.dispose(); body.remove(); }
  };
}
