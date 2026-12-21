# Optimal competitive ratios for strategy-proof facility reallocation

Bart de Keijzer and Dominik Wojtczak, [*Facility Reallocation on the Line*, arXiv:2103.12894v1, §7, p. 25](https://arxiv.org/pdf/2103.12894v1#page=25), write

> We conjecture that the competitive ratio of Theorem 4 is the best achievable among the strategy-proof mechanisms.

## Model

Use the basic single-facility model of §2, the online competitive ratio of §5 and individual strategy-proofness of §2 as studied in §6. Write \([m]=\{1,\dots,m\}\). For positive integers \(n,T\), a public starting point \(s\in\mathbb R\), and a report matrix \(x=(x_i^t)\in\mathbb R^{n\times T}\), a deterministic mechanism without transfers returns a path \(y=M(x)\in\mathbb R^T\), with \(y^0=s\). It may know \(n,T,s\). At stage \(t\) its output \(y^t\) depends only on these parameters and the reports through stage \(t\).

For every true matrix \(x\), every \(i\in\{1,\ldots,n\}\) and every replacement row \(u\in\mathbb R^T\), individual strategy-proofness requires
\[
 \sum_{t=1}^T |x_i^t-M(x)^t|
 \le \sum_{t=1}^T |x_i^t-M(u,x_{-i})^t|.
\]
For any path \(v\) with \(v^0=s\), put
\[
 C_x(v)=\sum_{t=1}^T\left(|v^t-v^{t-1}|+
                   \sum_{i=1}^n|v^t-x_i^t|\right),
 \qquad \mathrm{OPT}(x)=\min_{v\in\mathbb R^T} C_x(v).
\]
The comparator knows the full input. Let \(\rho_{n,T,s}(M)\) be the supremum of \(C_x(M(x))/\mathrm{OPT}(x)\) over all positive-optimum inputs, with no additive term. The bounds also hold if zero cost is required on zero-optimum inputs. At fixed \(n\), write \(\rho_n(M)=\sup_{T,s}\rho_{n,T,s}(M)\) for a family of such rules.

## Theorem

For each positive integer \(n\), over all deterministic online individually strategy-proof mechanisms,
\[
 \min_M \rho_n(M)=R_n=
 \begin{cases}
 (n+3)/(n+1)& n\text{ odd},\\
 (n+4)/n & n\text{ even}.
 \end{cases}
\]
The rule returning the \(\lceil n/2\rceil\)-th smallest current report at every stage attains the minimum. For every \(s\), every \(T\ge2\) and every such mechanism,
\[
 \rho_{n,T,s}(M)\ \ge\
 \begin{cases}
 R_n & n\text{ odd},\\
 R_n-\dfrac{8}{k\sqrt{T-1}} & n=2k.
 \end{cases}
\]

Moreover, if \(\rho_{n,T,s}(M)<R_n\), then on any prefix of length \(t<T\) with at most \(\lceil n/2\rceil\) reports different from \(s\) at each stage, every output through \(t\) equals \(s\). The identities of those reporting away from \(s\) may vary from stage to stage.

The theorem concerns the online competitive ratio. It makes no assertion about rules with future information, randomization or coalitional deviations.
