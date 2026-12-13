# Binary flags for one-zero words

This note describes the proof in [FlagSolution.lean](FlagSolution.lean). The name `Flag` refers to nested binary subspaces. All random choices in the proof range over finite sets. The choice of a good table involved optimization, but every inequality and the existence of every required finite family are proved in Lean.

## 1. The obstruction

Give each sign in a ternary word weight $1/2$ and its single zero weight $x>0$. Words of length $b$ with exactly one zero have total weight $bx$. We seek a subfamily of weight at least $\eta bx$ in which a zero-sum triple with equal coordinate sums is diagonal.

Orient a word by its majority sign, with ties assigned to the positive sign. Let $S$ be its set of positions with that sign, and $i$ its zero position. A rule selects some pairs $(S,i)$. In a nonconstant zero-sum triple with equal sums, the zero positions must be distinct. Outside them the signs agree. At the three distinguished positions the signs alternate cyclically. Thus [FlagCore.lean](FlagCore.lean) reduces the obstruction to selecting all three pairs

$$
(A\cup\{j\},i),\quad(A\cup\{k\},j),\quad(A\cup\{i\},k)
$$

for three distinct positions outside $A$. The argument covers both orientations. For $b\ge7$ the majority has size at least three.

## 2. Keeping all three tests on the same random sample

Replace $S\subset S\cup\{i\}$ by the corresponding coordinate subspaces $X\le Y$ in $\mathbb F_2^b$. For a random linear form $a$, intersect both spaces with its kernel. When $a$ is nonzero on $X$, both dimensions drop by one. When it is zero on both, both dimensions stay fixed. The remaining case rejects the pair.

The inductive invariant in [CutWheel.lean](CutWheel.lean) prohibits three upper spaces $U,V,R$ of dimension $\ell+1$ in an ambient space of dimension at most $\ell+2$ from simultaneously passing the tests on

$$
(U\cap V,U),\quad (V\cap R,V),\quad(R\cap U,R),
$$

when each intersection has dimension $\ell$. If all tests survive, vanishing on one lower space forces vanishing on its upper space and hence on the next lower space around the cycle. Otherwise all three dimensions drop together. Intersection with a kernel commutes with pairwise intersection. This is what allows a common random sample for all words.

With $t$ prefix rows left, the survival probability for $\ell>3$ obeys

$$
P(t+1,\ell)=(1-2^{-\ell})P(t,\ell-1)+2^{-\ell-1}P(t,\ell).
$$

At $\ell=3$ the window is used immediately. At $t=0$ higher ranks fail. [FlagPrefix.lean](FlagPrefix.lean) proves a lower bound of $(15/16)2^{\ell+1}/(2^{\ell+1}-1)-2^{\ell-t}$, and hence at least $15/16$ at $t=2b+2$ for $3\le\ell\le b$. [CutMass.lean](CutMass.lean) constructs the finite sample space.

## 3. A window of seven rows

Group the rows in blocks of widths $(1,2,2,1,1)$. For a space $X$, first restrict to vectors killed by all earlier blocks. Record its image under the current block. A scalar has two possibilities. A pair of forms has five, namely zero, the three lines in $\mathbb F_2^2$, and the whole plane. Thus the signature has $2\cdot5\cdot5\cdot2\cdot2=200$ values. [FlagTable.lean](FlagTable.lean) selects 114 signature extensions. It does not require the seven-row map to have full rank.

For a codimension-one inclusion, at most one block can change. If it does, it gains one dimension. [FlagJump.lean](FlagJump.lean) encodes this change by its block and a direction. Each row of the table selects at most two directions in a single block.

The safety proof in [WheelProof.lean](WheelProof.lean) has two parts.

- If the lower profiles coincide, cut off all blocks preceding the selected block. The three lower tails coincide by [ProbeCover.lean](ProbeCover.lean). At most two different upper images occur. Among the two forms and their sum, there is a probe zero on the common lower tail and nonzero on all three upper tails. This is impossible. In the quotient there are three different lines in a space of dimension at most two over $\mathbb F_2$. Their nonzero representatives sum to zero.
- Otherwise the common intersection has dimension two. Each of its three extensions has a visible first change. Two different keys give an arc in the finite graph of [FlagGraph.lean](FlagGraph.lean). A repeated key forces a later change. [KeyArcs.lean](KeyArcs.lean) uses the table checks to rule out a directed triangle and the case of precisely two equal keys. Three equal keys give equal lower profiles.

The proof works with subspaces directly. [RankSquare.lean](RankSquare.lean) proves the separation and dimension facts used here.

## 4. Exact mass

For nested residual spaces of dimensions $r\le s\le4$, one uniform linear form is inactive on both, active only on the larger, or active on both, with respective probabilities

$$
2^{-s},\quad 2^{-r}-2^{-s},\quad 1-2^{-r}.
$$

For two rows $a,g$, the involution $g\mapsto g+a$ preserves the second rank increments. It exchanges the two line choices when a direction bit is needed. If both spaces need this bit, they use the same bit. [PlaneMass.lean](PlaneMass.lean) proves the averaging identity. Treating these bits as independent would give incorrect counts.

[FlagCount.lean](FlagCount.lean) tracks both ranks and both signatures. [MassValue.lean](MassValue.lean) and [WindowMass.lean](WindowMass.lean) prove that the accepted fraction for ranks three and four is

$$
\frac{363917824}{16^3\cdot512^2}
=\frac{90979456}{2^{28}}.
$$

The first denominator includes a redundant averaging bit for each plane. Combining the result with the finite prefix bound gives $\eta=10661655/33554432$. Averaging yields a single simultaneous choice of the word family for every required block length.

## 5. From finite families to the limit

[FlagBlock.lean](FlagBlock.lean) concatenates blocks. A translated cap set constrains the tuple of block sums. Any surviving zero-sum triple must have equal sums block by block, so the local guarantee applies. If $z<\Lambda$ and $3r^b\le z\eta bx$, the construction gives a uniform exponential rate $r$ at weight $x$.

[FlagGoal.lean](FlagGoal.lean) uses $z=2.22967576592$ from the stronger v3 bound, lengths $253,647,143,184$ and the four rational prices in [prices.json](prices.json). With $D=12+44s$ and $N=48+2Dv$, the four comparisons are

$$
22s^{253}<253\eta z/3,\qquad Dv^{647}<647\eta z/3,
$$
$$
Np^{143}<143\eta z(4+4z)/3,\qquad 16q^{184}<184\eta z/3.
$$

The fiber construction of [FlagFill.lean](FlagFill.lean) supplies the two prices $Np$ and $128q$. We round them down to $161.64833856$ and $128.69689941$. [FlagOuter.lean](FlagOuter.lean) uses the inherited 28-step walk, the matrix lower bound and both tilted tail bounds. Its rational target is $222969266/10^8$. The convergence theorem identifies the supremum with the ordinary limit. All inputs to the final theorem are discharged by [FlagSolution.lean](FlagSolution.lean).

## 6. Reproduction and scope

Run the commands in the [repository README](../../README.md). The [Python forward calculation](forward.py) checks binary cosets, finite geometry, walk coefficients and exact integer comparisons. The [second calculation](second.py) uses [a C++ enumerator](Direct.cpp), reverse walks and directed rational rounding. They reuse the forward and reverse walk primitives in v3 respectively. The [bridge](flag_bridge.py) compares the published certificate with Lean literals. Neither checker is imported by the proof.

[search_flags.py](search_flags.py) gives an optional CP-SAT model with 519 variables and 4,207 forbidden subsets. Running `python3 search_flags.py 3 12211 60` with OR-Tools installed writes candidates to a separate file. The time limit and solver version can affect the result. The distributed witness is [flag.json](flag.json), and verifying it requires no optimizer. The optimization makes no assertion of optimality.

See [NOTICE](../../NOTICE.md) for the inherited results, changes and license.
