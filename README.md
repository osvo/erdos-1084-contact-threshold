# When are almost all pairs of congruent balls in contact?

Juan Camilo Osorio-Oviedo · 1 January 2027

[Manuscript](paper/contact.pdf) · [LaTeX](paper/contact.tex) · [Lean proofs and scope](lean/README.md) · [Finite checks](checks.py) · [Quadratic forms](check_forms.py)

Let $f_d(n)$ be the maximum number of contacts among $n$ congruent balls with disjoint interiors in $d$ dimensions. Let $D_d(n)=\binom n2-f_d(n)$ count the missing pairs at the optimum.

**Transition.** As $d$ tends to infinity, for every sequence with $n\ge2$ the contact fraction tends to one if and only if $n=o(d^{3/2})$. For every fixed $\epsilon>0$, uniformly for $n\ge(2+\epsilon)d$,

$$
D_d(n)=\Theta_{\epsilon}\left(n^2\min\left\{1,\max\left\{d^{-1/3},n^2/d^3\right\}\right\}\right).
$$

The manuscript gives sharp constants in part of this range. The argument uses a bounded diagonal scaling of the squared-distance matrix, moment estimates for a centred configuration, and projections of classical ovoid codes. It also treats fixed dimensions, a restriction on large subsets of a binary quadratic-form construction and an exponential lower bound for the optimal linear coefficient.

## Scope and related work

This is **partial progress on [Erdős problem 1084](https://erdosproblemaday.com/problem/1084)**. See [Erdős, 1975, p. 102](https://www.renyi.hu/~p_erdos/1975-25.pdf#page=4) and the [problem statement](https://erdosproblems.ai/wiki/problems/distance_problems/E1084). The order of missing pairs does not determine the order of the contacts when the latter are sparse. In particular the manuscript leaves the exact best linear coefficient in general dimension open.

[Ziyu Neroli](https://github.com/OurGoldbachProofs/Our-Proof-Nero/blob/ee2ee21bd4c36ef7533072a0280c80b0212f4bea/Erd%C5%91s%20Problem%201084%EF%BC%9A%20Contact%20numbers%20of%20congruent%20balls%20in%20high%20dimensions/paper.pdf) previously treated the limiting fraction $1/2$ above the transition up to $d^2/16$, the moving-window method at fixed dimension and the construction with fraction approaching $1/12$ in a larger range. Our paper specifies which centred-moment identities we use from that work, as well as its relation to other results near $2d$. Our restriction on selecting subsets of one construction is not a bound for all packings.

## Verification

The [Lean guide](lean/README.md) describes the formal statements and gives the exact versions and reproduction instructions. The threshold theorem and a uniform finite two-sided comparison are among the formal results. Parts of the manuscript, including its general prime-power sharp examples and the algebraic-geometry argument, rely on written proofs.

Run the following with standard Python 3.10 or newer, with assertions enabled.

```sh
python3 checks.py
python3 check_forms.py
```

The first program checks weights at odd primes through 13, selected binary projections through 16, all pairs of the 529-letter alphabet and an integer inequality for the rate. The second checks small binary quadratic-form examples with the Walsh transform and a direct selection test. These computations are supplementary except for the indicated finite arithmetic. The manuscript includes the arguments for general parameters.

To rebuild the manuscript, run `pdflatex -no-shell-escape -halt-on-error contact.tex` three times in `paper/` with a standard TeX Live installation. File checksums are in [SHA256SUMS](SHA256SUMS).

## Contributions and review

Juan Camilo Osorio-Oviedo directed the project. OpenAI Codex agents developed the arguments, wrote the manuscript, implemented the checks and formalized the indicated results. Separate AI reviewers examined the arguments and sources. No independent human mathematical verification or peer review is claimed.

The definitions adapted in `lean/ContactPairs.lean` retain their attribution and [Apache 2.0 license](lean/APACHE-2.0.txt). No third-party papers or library binaries are bundled.
