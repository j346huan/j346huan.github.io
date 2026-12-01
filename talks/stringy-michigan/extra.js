import { typeset, motion } from '../../manim/slide-utils.js';

const slides = {
  polynomials: [
    [0, String.raw`$E(\mathrm{pt})=1$ and $E(\mathbb P^1)=1+uv$.`],
    [1, String.raw`Remove a point: $E(\mathbb A^1)=uv$. Remove another: $E(\mathbb C^*)=uv-1$.`],
    [2, String.raw`Stratify $\mathbb P^n=\mathbb A^0\sqcup\mathbb A^1\sqcup\cdots\sqcup\mathbb A^n$: $$E(\mathbb P^n)=1+uv+\cdots+(uv)^n=\frac{(uv)^{n+1}-1}{uv-1}.$$`],
    [3, String.raw`An elliptic curve $C$ has $h^{1,0}=h^{0,1}=1$, so $E(C)=1-u-v+uv$.`],
    [4, String.raw`Blow up a point of a smooth surface $S$: $$E(\operatorname{Bl}_pS)=E(S)-E(\mathrm{pt})+E(\mathbb P^1)=E(S)+uv.$$ Each blow-up raises $h^{1,1}$ by one: different resolutions have different Hodge numbers.`]  ],
  discrepancies: [
    [0, String.raw`For Gorenstein $Y$ and a log resolution $f:X\to Y$ with exceptional divisors $D_i$, the <em>discrepancies</em> $a_i$ and <em>log discrepancies</em> $\nu_i=a_i+1$ are defined by $$K_X=f^*K_Y+\sum_ia_iD_i.$$`],
    [1, String.raw`$Y$ is <em>terminal</em> if all $\nu_i\gt1$, <em>canonical</em> if all $\nu_i\geq1$, and <em>log-terminal</em> if all $\nu_i\gt0$; $f$ is <em>crepant</em> if all $\nu_i=1$.`],
    [2, String.raw`Blow up the point: the cone $\{xy=z^2\}$ has $D=\mathbb P^1$ with $\nu=1$, a smooth point of an $n$-fold has $D=\mathbb P^{n-1}$ with $\nu=n$, and the $n$-dimensional node $\{x_1^2+\cdots+x_{n+1}^2=0\}$ has $D$ a smooth quadric in $\mathbb P^n$ with $\nu=n-1$.`]
  ],
  stringy: [
    [0, String.raw`Blow up a point $p$ of a smooth $n$-fold $Y$: $D=\mathbb P^{n-1}$ and $a=n-1$, so $$E_{\mathrm{st}}(Y)=E(Y\setminus p)+E(\mathbb P^{n-1})\cdot\frac{uv-1}{(uv)^n-1}=E(Y\setminus p)+1=E(Y).$$`],
    [1, String.raw`The factor $\frac{uv-1}{(uv)^{\nu}-1}=\frac1{E(\mathbb P^{a})}$, with $\nu=a+1$, undoes the blow-up.`],
    [2, String.raw`The cone $\{xy=z^2\}$: $D=\mathbb P^1$ and $a=0$, so $E_{\mathrm{st}}(Y)=E(Y\setminus0)+E(\mathbb P^1)=E(X)$.`],
    [3, String.raw`The threefold node $\{xy=zw\}$: blowing up the origin gives $D=\mathbb P^1\times\mathbb P^1$ with $a=1$, so $$E_{\mathrm{st}}(Y)=E(Y\setminus0)+\frac{(1+uv)^2}{1+uv}=E(Y\setminus0)+1+uv.$$`]
  ],
  family: [
    [0, String.raw`Threefold node $\{xy=zw\}$: blowing up the origin gives $E_x=\mathbb P^1\times\mathbb P^1$, so $$\sigma(x)=h^{1,1}(E_x^{[1]})-h^0(E_x^{[2]})-h^0(E_x^{[1]})=2-0-1=1.$$`],
    [1, String.raw`So $\sigma(x)$ is the local $\mathbb Q$-factoriality defect: the plane $\{x=z=0\}$ is a Weil divisor that is not $\mathbb Q$-Cartier, and it spans $\operatorname{Weil}/\operatorname{Cart}$.`],
    [2, String.raw`Now let $Y=\{xy=z^2-tw^2\}\subset\mathbb A^5$: a family of nodes along the $t$-axis, with $U_\alpha=\{t\neq0\}$.`],
    [3, String.raw`Each slice is $xy=(z-\sqrt t\,w)(z+\sqrt t\,w)$. A loop around $t=0$ swaps the two factors, hence the two families of planes.`],
    [4, String.raw`So $G_\alpha=\mathbb Z/2$ acts by $-1$ on the stalk: $\sigma(x)=1$ but $\delta_\alpha=0$.`]
  ],
  model: [
    [0, String.raw`For the node $\{xy=zw\}$, blowing up the plane $\{x=z=0\}$ is a small $\mathbb Q$-factorial model: it contracts a single curve $\mathbb P^1$.`],
    [1, String.raw`Blowing up that curve gives a divisor $F\cong\mathbb P^1\times\mathbb P^1$ of discrepancy $1$, so $c=1\geq\delta=1$.`],
    [2, String.raw`For the family $\{xy=z^2-tw^2\}$, $\sqrt t$ does not lie in $\mathcal O_{Y,\eta_\alpha}^{\mathrm h}$, so the plane is not defined there: the local ring is already $\mathbb Q$-factorial and $\delta_\alpha=0$.`],
    [3, String.raw`In both cases $c\geq\sum_\alpha\delta_\alpha$.`]
  ],
  questions: [
    [0, String.raw`Which class of singularities makes Batyrev's conjecture true? The counterexamples are already hypersurfaces.`],
    [1, String.raw`Is there a correction of Batyrev's stringy $E$-function that admits a cohomology theory and satisfies mirror symmetry?`],
    [2, String.raw`Is the $\mathbb P^1$ factor necessary when $n=5$?`]
  ]
};
const markup = text => text.replace(/\$\$(.+?)\$\$/g, '<div style="text-align:center;margin:9px 0" data-math="$1"></div>').replace(/\$(.+?)\$/g, '<span data-math="$1"></span>');

export function createExtra(slide) {
  const body = document.createElement('div');
  body.style.cssText = 'position:absolute;left:47px;top:138px;width:866px;color:#000';
  body.innerHTML = slides[slide.dataset.extra].map(([from, text]) => '<div data-from="' + from + '" style="position:relative;padding-left:29px;margin-bottom:14px"><span style="position:absolute;left:7px;color:#3333b3">•</span>' + markup(text) + '</div>').join('');
  slide.append(body);
  typeset(body);
  if (slide.dataset.extra === 'discrepancies') body.querySelectorAll('path[data-c="1D44E"],path[data-c="1D708"]').forEach(path => { (path.closest('g[data-mml-node="msub"]') || path.parentNode).style.color = '#b8202f'; });
  const items = [...body.children], timeline = motion();
  let step = -1, disposed = false;
  return {
    animated: true,
    async play(next = 0) {
      if (disposed) return;
      timeline.cancel();
      const incoming = next === step + 1 ? items.filter(item => Number(item.dataset.from) === next) : [];
      step = next;
      items.forEach(item => {
        item.style.visibility = Number(item.dataset.from) <= next ? 'visible' : 'hidden';
        item.style.opacity = incoming.includes(item) ? '0' : '1';
      });
      await timeline.run(.3, alpha => incoming.forEach(item => { item.style.opacity = String(alpha); }));
    },
    dispose() { disposed = true; timeline.dispose(); body.remove(); }
  };
}
