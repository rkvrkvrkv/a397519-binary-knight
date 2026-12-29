# A moving-window bound for one-way singlet extraction

Supplement to the review of CHSH-One-Way v2, 28 December 2026. No priority claim.

Use the notation of the draft, with $k=1/[4(\sqrt{2}-1)]$.
For any integer $m\ge1$ choose $0<h\le\pi/4$ such that
$2h(m-1)\le\pi/2$. Then

$$
  \mathcal F_{m+1}(\beta)\ \ge\ \frac12+
  km\,\frac{\beta\sin h-2h}{\pi/4+h}.
$$

In particular a single bit at $\beta=2.01$ and $h=0.0945$ gives
$\mathcal F_2(2.01)>0.50045437$. The gain at $h=\sqrt{\delta}$
for $\beta=2+\delta$ is asymptotic in this lower bound to
$8k\delta^{3/2}/(3\pi)$ for $m=1$.

## Proof

As in Section 2 of the draft, use reflection blocks $a,b\in[0,\pi/2]$
with Bell operator $W(a,b)$. Its formula extends to every real first angle.
The local lemma of that section remains valid with any such angle
$\theta$. The two nonnegative eigenvalues, in either order, are
$2\sqrt{1\pm\sin(2\theta)\sin(2b)}$, and still sum to at most four.
The continuous positive-part construction therefore produces a Bob
channel depending only on $\theta$ and $b$.

Set $L=\pi/2+2h$ and $D=L/m\ge2h$. For a fixed $u\in[0,D)$ put
$\theta_j=-h+u+jD$ for $0\le j<m$. If $a$ lies in the half-open window
$[\theta_j-h,\theta_j+h)$, Alice keeps the qubit and sends $j$.
The windows are disjoint. Bob uses the channel of the local lemma at
$\theta_j,b$. In the complement Alice sends a fallback symbol and both
prepare a fixed product state of overlap $1/2$. Each choice of $u$ defines
a deterministic, trace-preserving protocol including all outcomes.

Average the excess over the fallback value over uniform $u$. The integral
of the sum over centers becomes $D^{-1}$ times an integral over
$[-h,\pi/2+h]$. For every fixed $a$, the acceptable centers span the whole
interval from $a-h$ to $a+h$ up to endpoints. Thus the average excess
operator on the $a,b$ fiber is bounded below by

$$
 \frac{k}{D}\int_{a-h}^{a+h}(W(\theta,b)-2I)\,d\theta
 =\frac{k}{D}(2\sin(h) W(a,b)-4h I).
$$

All integrands are bounded and measurable. The same calculation holds
on the joint spectral representation by integration against the state,
including if the state has coherences between blocks.
Taking the expectation and selecting one fixed offset at least as good
as its mean proves the claim without requiring shared randomness.
The numerical assertion follows from the alternating Taylor lower
bound through degree seven for $\sin h$, $\pi<355/113$ and
$\sqrt{2}<1.414214$.

## Optional endpoint

With $m=M\ge2$ and $h=\pi/(4(M-1))$ the windows tile the real
line if continued periodically. The $M$ listed centers already
cover $[0,\pi/2]$ for every $0<u<D$. There is no fallback. This yields
$\mathcal F_M(\beta)\ge\tfrac12+k(\beta\sin(h)/h-2)$.
