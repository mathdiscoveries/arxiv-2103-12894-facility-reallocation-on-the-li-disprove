# Proof

Fix \(n,T,s\) and the mechanism. Use coordinates relative to \(s\), so the start is 0. This translates the inputs and outputs of the given rule together and requires no symmetry of the rule. Set \(h=\lceil n/2\rceil\). In both parities \(R_n=(n-h+2)/h\).

## 1. Incentives on prefixes

For each \(m\le T\), the outputs through \(m\), with the original horizon parameter \(T\), are strategy-proof for costs through \(m\). Indeed, fix a true prefix, a deviating row prefix and arbitrary reports for everyone after \(m\). Run the deviation with this continuation. Give the deviator as true locations after \(m\) exactly the resulting facility positions, leaving the other agents' locations fixed. The deviation still reports the original continuation and incurs zero future distance. Truth incurs nonnegative future distance. Online causality preserves both prefixes, so any strict prefix gain would be a strict full gain.

In particular, with the past fixed, the current outcome is individually strategy-proof for current distances alone. Earlier costs cancel. Two consequences will be used repeatedly.

* Replacing one current report by the current outcome leaves that outcome unchanged. A true type at that outcome can obtain distance zero by giving the old report. The replacement may be repeated one agent at a time.
* Increasing one report from \(a\) to \(b>a\) cannot decrease the output from \(u\) to \(v<u\). Truth at \(a\) would require \(a\ge(u+v)/2\), and truth at \(b\) would require \(b\le(u+v)/2\).

## 2. A strict improvement would force the facility to stay at the start

Suppose \(T\ge2\) and the ratio at this fixed horizon and start is strictly below \(R_n\). We prove the prefix assertion in the statement by induction on \(t<T\). Assume the assertion for all shorter prefixes. At time \(t\) use a second induction on the total number of nonzero entries **before** \(t\). Each stage under consideration has at most \(h\) nonzero entries.

First suppose all preceding entries are zero. If the current output is \(z\ne0\), select \(h\) agents including everyone currently away from zero and change their current reports to \(z\). The output remains \(z\) by Section 1. Complete the input by zeros. The mechanism travels from 0 to \(z\), pays \((n-h)|z|\) in current service, and pays at least \(|z|\) in the next stage since
\[
 |w-z|+n|w|\ge |z|
\]
for every next output \(w\). Staying at zero costs \(h|z|\), and the optimum is positive since a report differs from the start. The ratio is at least \(R_n\), a contradiction.

Now suppose some preceding entry is nonzero. If the current output is \(z\ne0\), again replace the reports of the selected \(h\) agents by \(z\). In this modified prefix, change just one earlier nonzero entry to zero. The second induction gives current output zero after that change. All earlier outputs in both prefixes were zero by the outer induction. The agent whose earlier report changed has current location either 0 or \(z\). Taking the prefix with the worse current distance for that agent as true, the alternative earlier report strictly improves the distance at \(t\) without affecting earlier costs. This contradicts prefix strategy-proofness and completes both inductions.

For odd \(n=2k+1\), take \(h=k+1\) agents at 1 and the other \(k\) at 0 in stage 1. Put everyone at 1 thereafter. The forced first output 0 costs \(h\) in service, and the second stage costs at least 1. Moving to 1 immediately and staying there costs \(1+k=h\). Thus the ratio is at least \((h+1)/h=R_n\), contradicting strict improvement. This includes \(n=1\).

## 3. Even counts and the cost of changing a prefix

Let \(n=2k\), \(k\ge1\), and \(L=T-1\). Suppose the mechanism has a bound \(R<R_n\) at this horizon and start. Write
\[
 \delta=k+2-kR,\qquad 0<\delta\le2,
\]
using \(R\ge1\). Split the agents into fixed halves \(P,Q\). The reference stage has \(P\) at 0 and \(Q\) at 1. On \(L\) reference stages the mechanism outputs only zeros by Section 2.

We construct a finite tree of inputs. At every stage \(t\le L\), given the actual history already built, let \(z_t\) be the output if the current stage is the reference stage. Write \(d_t=|z_t-1|\). There are two choices.

* On a **test**, put \(P\) at \(z_t\) and \(Q\) at 1. The actual output \(y^t\) is \(z_t\) by Section 1.
* On a **reset**, put everyone at 1. Write \(e_t=|y^t-1|\). This choice specifies the reports only and imposes no condition on the mechanism's memory.

Stage \(T\) is always a reset. Let \(I\subseteq[L]\) denote the test times and set
\[
 A=\sum_{t\in I}d_t,\qquad B=\sum_{t\in[T]\setminus I}e_t.
\]
Each branch defines an ordinary fixed input, since \(z_t\) is determined before the choice at \(t\).

The key inequality on every branch is
\[
 L\le 2\sum_{t=1}^L d_t-A+B. \tag{1}
\]
Start with \(L\) reference stages and replace them by the branch stages in chronological order. At step \(t\) the earlier stages already equal the branch and all later stages through \(L\) are still reference stages. Let \(G_t\) be the sum of absolute facility positions from \(t\) through \(L\) **before** this replacement. Thus \(G_1=0\) by Section 2, the current absolute position is \(|z_t|\), and the sum strictly after \(t\) **after** replacement is \(G_{t+1}\), with \(G_{L+1}=0\).

Replace the reports of \(P\) at \(t\) one at a time. For a single replacement with new report \(b\), let \(u,v\) be the old and new current outputs. Let \(H,H'\) be the old and new sums of absolute outputs from \(t+1\) through \(L\). These are exactly the changing agent's future prefix costs, because that agent belongs to \(P\) and all those future reports are zero. Prefix strategy-proofness through \(L\) with the new report true gives
\[
 |b-v|+H'\le |b-u|+H,\qquad H'-H\le |u-v|.
\]
On a test every current output stays fixed. On a reset the reports increase from 0 to 1, so the successive outputs are nondecreasing by Section 1. The sum of their absolute changes therefore equals \(|y^t-z_t|\). Summing the single-agent bounds yields
\[
 G_{t+1}\le G_t-|z_t|+\mathbf1_{t\notin I}|y^t-z_t|.
\]
Telescoping gives
\[
 L-\sum_{t=1}^L d_t\le \sum_{t=1}^L|z_t|
 \le \sum_{t\le L,\ t\notin I}|y^t-z_t|
 \le \sum_{t=1}^L d_t-A+B,
\]
which proves (1). No coalition incentive constraint has been used.

## 4. Testing at random times

On each branch the comparator that moves to 1 and stays there costs \(1+kA\). Total service by the mechanism is \(kA+2kB\). Define
\[
 J=\sum_{t<L,\ t,t+1\in I}d_t .
\]
The mechanism's movement is at least \(2A-2J-2B-1\). Indeed, for a maximal consecutive run of tests from \(a\) to \(b\), the movement from time \(a-1\) through time \(b+1\) is at least
\[
 |y^{a-1}-y^b|+|y^b-y^{b+1}|
 \ge 2d_b-|y^{a-1}-1|-|y^{b+1}-1|.
\]
The edge sets counted for different runs are disjoint. The run ends contribute \(\sum_b d_b=A-J\), each reset is charged at most twice, and the initial point incurs at most one deduction of 1. The final reset ensures every run has a right boundary.

The ratio bound now gives both
\[
 2kB\le R(1+kA),\qquad
 (k+2)A+(2k-2)B-2J-1\le R(1+kA).
\]
All inputs here have positive optimum since \(Q\) reports 1. In particular
\[
 \delta A\le R+1+2J. \tag{2}
\]

Choose each of the first \(L\) stages independently as a test with probability \(p=\delta/4\), otherwise as a reset. This is a finite weighted average over input branches for a deterministic rule. Since \(d_t\) is fixed by earlier choices, with \(D=\mathbb E A\) we have
\[
 D=p\,\mathbb E\sum_{t=1}^L d_t,\qquad
 \mathbb E J=p\,\mathbb E\sum_{t<L,\ t\in I}d_t\le pD.
\]
By (2), \(D\le 2(R+1)/\delta\). Taking expectations in (1) and using the service bound,
\[
 L\le (2/p-1+R/2)D+R/(2k).
\]
Consequently
\[
 \delta^2 L\le 16(R+1)+\delta(R-2)(R+1)+\delta^2 R/(2k)
 \le 64 .
\]
Indeed \(R=1+(2-\delta)/k\le3-\delta\), so the three terms are bounded above by \(64-16\delta\), \(4\delta\) and \(3\delta\), respectively. This proves the claimed estimate by taking \(R\) to be the fixed-horizon ratio whenever it is below \(R_n\). Otherwise the estimate already holds. Letting \(T\) grow gives the full even lower bound even for horizon-dependent rules.

## 5. Attainment

For completeness, use the lower median of the reports, as in [Theorem 4 of the source](https://arxiv.org/pdf/2103.12894v1#page=21). With other reports fixed at one stage, the output is the reporting agent's location projected onto the interval between ranks \(h-1\) and \(h\) among the others, using infinite endpoints for missing ranks. Truth minimizes that stage's distance and no report affects another stage. Summation proves individual strategy-proofness.

Write \(m_t\) for this median, \(v_t\) for any comparator, \(r_t=|m_t-v_t|\), and \(S_t(w)=\sum_i|w-x_i^t|\). At least \(h\) reports are on the side of \(m_t\) away from \(v_t\), including equality at \(m_t\). Each contributes at least \(r_t\) at \(v_t\) and saves exactly \(r_t\) at \(m_t\). The others increase by at most \(r_t\) each. Thus
\[
 S_t(v_t)\ge h r_t,\qquad S_t(m_t)\le S_t(v_t)-(2h-n)r_t .
\]
By the triangle inequality, movement increases by at most \(2\sum_t r_t\) from the common start. Hence
\[
 C_x(m)\le C_x(v)+(n+2-2h)\sum_t r_t
 \le \frac{n+2-h}{h}C_x(v)=R_n C_x(v).
\]
Taking an optimal comparator completes the proof. All-zero relative reports also give zero cost.

## Scope of the formal verification

All local inequalities, finite summations, adaptive tree bounds, and algebraic steps are formally proved in the archived pure-kernel Lean 4 formalization (`FacilityReallocation/*.lean`, `FacilityReallocation/Sanity.lean`, and `FacilityReallocation/Verify.lean`), with archived build and axiom-audit evidence in `FacilityReallocation/receipt.json`. The arguments for arbitrary horizons, histories, and real reports are the inductions and inequalities proved in Lean above.
