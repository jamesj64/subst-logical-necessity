# Hyperedge towers: an attainable upper bound strictly below the unbounded-arity logic

Exploratory proof, 9 December 2026. This is a separate research note, not a revision of the submitted manuscript. [Previous hyperedge construction](hyperedge-arity.md) · [Finite regression check](check-hyperedge-towers.mjs).

**Result.** The old unbounded-arity logic $H_\infty$ is **not** external validity. Allow finitely many successive duplicated levels on each hyperedge, rather than one. If $T_h$ bounds the number of levels on each edge by $h\ge 1$, and $T_\infty$ allows arbitrary finite heights, then
$$
  \mathrm{Val}_{\mathrm M}\ \subseteq\ T_\infty
  = \bigcap_{h\ge1} T_h
  \ \subsetneq\ \cdots\ \subsetneq\ T_3
  \ \subsetneq\ T_2\ \subsetneq\ T_1 = H_\infty .
$$
Here $T_\infty$ is strictly below **each** finite stage. All these logics are attainable over every atomic assignment, with substitution witnesses of modal depth at most three, **independent of tower height**. Nothing here establishes either $T_\infty=\mathrm{Val}_{\mathrm M}$ or attainability of $\mathrm{Val}_{\mathrm M}$.

## Frames

Fix a finite nonempty set $X$, distinct nonempty edges $e\subseteq X$, positive heights $k_e$, and multiplicities $m_{e,j}\ge2$ for $1\le j\le k_e$. A coordinate consists of nonempty $Y\subseteq X$ and levels $0\le l_e\le k_e$, with $e\subseteq Y$ whenever $l_e>0$. A coordinate has a single world, except when $Y=e$, $l_e=j>0$ and all other levels are zero: this **elementary** coordinate has $m_{e,j}$ worlds. Accessibility lowers the vertex set and all levels, ignoring copy labels. The endpoint of $u$ is $(\{u\},0)$. From a positive elementary coordinate on $e$, the only nontrivial clusters reachable are elementary coordinates on that same $e$ at equal or lower levels. Distinct edges may overlap as subsets of $X$.

Take frame-validity logics for the specified height bounds, with no arity bound. At height one this is the previous $H_\infty$ (if one's presentation permits multiplicity one, doubling a single-copy elementary coordinate and collapsing the twins gives the same validity logic). Cones are frames of the same kind: restrict vertices, delete inactive edges, and truncate positive levels at the chosen coordinate. Disjoint unions of vertex data plus a fresh isolated vertex are also allowed. Each component's old cone is then a generated subframe, and the new top is not duplicated.

## The depth-three decoder

Fix a target and write $e$ for its edges, $h$ for source edges. Choose a fresh propositional partition $(A_i)_{i\in X}$ of the target colors. For each target $e,j$, choose a separate guard letter $g_{e,j}$ and an exhaustive propositional partition $(D_{e,j,d})_{d<m_{e,j}}$ of its labels, all using independent fresh letters and with nonempty propositional cells. Put $P_i=\Diamond\Box A_i$, $R_i=m\land A_i$ with a fresh marker $m$. Within the following display abbreviate $g_{e,j}$ by $g_j$ and $D_{e,j,d}$ by $D_{j,d}$; the tests are separate for each $e$:
$$
\begin{aligned}
 B_e={}&\Box\bigvee_{i\in e}A_i
 \ \land\ \Box\bigwedge_{i\in e}(R_i\to\Box A_i)\\
 &\land\ \Box\bigwedge_{j=1}^{k_e}\left(g_j\to
   \left[\bigwedge_{i\in e}\Diamond R_i\ \land   \bigwedge_{d<m_{e,j}}\Diamond(g_j\land D_{j,d})\ \land   L_j\ \land\ \bigwedge_{q>j}\Box\neg g_q\right]\right),\\
 L_1={}&\top,\qquad L_j=\Diamond g_{j-1}\quad(j>1),\qquad
 Q_{e,j}=\Diamond(g_j\land B_e).
\end{aligned}
$$
Here and below $q>j$ ranges only over this edge's levels. **All rank-transition requirements sit inside a single persistent condition** $B_e$: a lower guard inherits the same condition. This is why modal depth does not grow with height.

In any valuation on any source frame, color each source vertex $u$ by the cell $c(u)$ at its endpoint. The positive $P_i$ at $(Y,l)$ are exactly $c[Y]$: endpoints see only themselves, and every possible permanent color must hold at some accessible endpoint.

**Extraction lemma.** If a world sees $g_j\land B_e$, it sees an elementary source coordinate on some $h$, of some level $a>0$, such that:

1. $c[h]=e$;
2. all target labels $d<m_{e,j}$ occur among its $g_j$-copies;
3. that coordinate satisfies $Q_{e,j}$ but no $Q_{e,q}$ for $q>j$;
4. for each $1\le t<j$, a strictly lower elementary coordinate **on the same $h$** realizes (1)–(3) at rank $t$.

Indeed, choose a witness and then an inclusion-minimal coordinate in its cone carrying a $g_j$-world. It inherits $B_e$. The label recurrence forces a $g_j$-world in every cell at that coordinate, since no strictly smaller one is guarded with $g_j$. There are at least two disjoint cells, hence this is an elementary coordinate. The first clause of $B_e$ forces $c[h]\subseteq e$. Conversely, each $i\in e$ occurs: the guarded point sees an $R_i$-world which, by reliability, has only $A_i$-endpoints in its nonempty cone. The exclusion clauses rule out all higher guards throughout the cone. When $j>1$, the chosen guard sees $g_{j-1}$ with the inherited $B_e$. Extract again. This new cluster is strictly lower, as its guard excludes $g_j$ throughout its cone; it must be on $h$ since every nontrivial cluster below the first is on $h$. Descending induction proves the lemma.

**Map.** Send $(Y,l)$ to the target coordinate with vertices $c[Y]$ and levels
$$b_e=\max(\{0\}\cup\{j:Q_{e,j}\text{ holds}\}).$$
If the image coordinate is elementary at $(e,j)$, select its copy by the unique $D_{e,j,d}$ true at the source world. This is well defined by (1): a positive level requires $e\subseteq c[Y]$. Forth follows because accessible successors cannot acquire endpoint colors or possibility tests absent at their predecessor.

For back, prescribe a target successor with vertices $Z$ and levels $t_e\le b_e$. For each $t_e>0$, apply the extraction lemma to $Q_{e,b_e}$ to choose an accessible elementary source coordinate $(h_e,a_e)$ realizing precisely rank $t_e$ as its maximum for $e$, with all its labels. Different target edges have **different source edges**, since $c[h_e]=e$. Keep only those positive source edge levels $a_e$, and use as vertices the union of the $h_e$ plus one available vertex of each color in $Z\setminus\bigcup_{t_e>0}e$. This is a nonempty accessible coordinate with exactly the prescribed colors. Each selected rank test survives because its elementary witness remains accessible. An unwanted positive or higher test would, by extraction, have to arise on a positive source edge retained at this coordinate. Its colors force that edge to be the selected $h_e$ for that very target edge, and the alleged higher witness would be accessible from the chosen elementary coordinate $(h_e,a_e)$, contradicting (3). Finally, if the prescribed target coordinate is elementary then no additional vertices or edges are needed: the source coordinate is exactly $(h_e,a_e)$, and (2) supplies the requested copy. This proves back, including when several source edges have identical color sets. Surjectivity onto the entire target from every source is neither assumed nor needed.

## Realizing the logic

Let $J$ be any one of these class logics, and $w=\operatorname{eval}(J,a)$ the classical evaluation with atomic assignment $a$ and $w(\Box C)$ iff $C\in J$. First, $w$ satisfies every member of $J$. For each outermost box of a given formula with invalid body, choose a cone countermodel and put the finitely many cones in disjoint components as above. Give the new top assignment $a$. Valid bodies hold throughout the amalgam, and every invalid outermost body still fails in its generated cone, so the top agrees with $w$ on the entire formula. This proves the claim, including formulas without boxes. Class validity is substitution-closed.

For $A\notin J$, restrict a countermodel to its generated cone, taking $t_0$ to be the falsifying top copy. For each target world $t$, let $\chi_t$ express its exact color and level pattern via $P_i,Q_{e,j}$, and its copy cell if needed. The extraction lemma shows the positive ranks form an initial segment, so the top fiber tests only positive colors, all top-rank tests, and possibly a copy cell. Replacing each letter $p$ of $A$ by the disjunction of fibers of target worlds where $p$ is true (empty disjunction $=\bot$) defines $\sigma$. On every source valuation the map above is a bounded morphism, so induction gives $N,z\models\sigma A$ iff the target satisfies $A$ at the image of $z$. Thus $\chi_{t_0}\to\neg\sigma A\in J$.

At $w$, every $P_i$ is true by a singleton permanent-color model. Every top-rank $Q_{e,k_e}$ is also true: on the one-edge frame on $e$ of target height and multiplicities, use only colors in $e$, assign the distinct endpoint colors, mark just endpoints with $m$, and set each $g_j$ precisely at the elementary level-$j$ copies, realizing all $D_{j,d}$ there. Each clause of $B_e$ holds at the top of that tower, so $\neg(g_{k_e}\land B_e)\notin J$. The identical model realizes all lower-rank tests too. If the target top is duplicated, number its copies so the propositional cell true under $a$ names $t_0$. Hence $w(\chi_{t_0})$, and by the preceding valid implication $w(\sigma A)$ is false. Combined with the forward half and substitution closure, this proves the McKinsey biconditional over **every** assignment. All $B_e$ have depth at most two, all fibers at most three. Thus the witness substitutions have depth at most three, even in the unbounded case. This is sharp by the [existing depth-two lower bound](../McKinsey/OptimalDepth.lean): these logics all omit Grzegorczyk because they include the one-edge, two-copy height-one counterframe among their frames.

## Explicit separation

For $s\ge 1$, independent guard letters $u_1,\ldots,u_s$ and a bit $b$, define
$$
\Theta_s=\Box\bigwedge_{j=1}^s\left(u_j\to
 [\Diamond(u_j\land b)\land\Diamond(u_j\land\neg b)
 \land L'_j\land U'_j]\right),
$$
where $L'_1=\top$, $L'_j=\Diamond u_{j-1}$ otherwise, $U'_s=\top$, and $U'_j=\Box\neg u_{j+1}$ otherwise. Put $S_s=\neg\Diamond(u_s\land\Theta_s)$.

A violation forces $s$ strictly descending nontrivial clusters, all on **one** edge: at each rank extract a minimal guarded coordinate, use the two opposite labels to force genuine duplication, and take the lower guard from there. Its exclusion of the preceding higher guard forces a strictly lower coordinate. Conversely a single-vertex edge with $s$ levels and two copies at every level refutes $S_s$: put $u_j$ only at level $j$ and distinguish its copies by $b$. Consequently $S_{h+1}\in T_h\setminus T_{h+1}$; the smallest new counterframe is a five-world example (two copies above two copies above one endpoint). Every finite frame has bounded height, which proves the intersection identity. In particular $S_2$ was valid in $H_\infty$ regardless of endpoint count or multiplicity but is not externally valid.

**Two parameters.** Independently bounding edge arity by $r$ and height by $h$ gives an attainable logic $T_{r,h}$ by the same proof: cone restriction, disjoint amalgamation, and the one-edge witnesses respect both bounds. These form a reverse-coordinatewise grid for $r,h\in\{1,2,\ldots,\infty\}$. Increasing either bound alone gives strict inclusion. The old [arity separator](hyperedge-arity.md#separators) still works at arbitrary height because a minimal guarded nontrivial cluster sees exactly the colors of a single edge; its counterexample has height one. The height separator works at arbitrary arity and its counterexample uses one vertex. Thus neither increased height nor increased arity can compensate for a decrease in the other bound when testing inclusion.

## Verification boundary

This is a mathematical proof with an independent proof review, **not a Lean-checked theorem**. The existing Lean proof for height one does not certify the extension. The accompanying deterministic [JavaScript check](check-hyperedge-towers.mjs) directly evaluates the modal clauses and checks equality between the images of source cones and the corresponding target cones. It exhausts the 32,768 assignments to two guards and one shared binary label on the five-world tower, with the single color fixed and every world reliable; eight assignments yield all five target worlds. It also checks a 63-world source against a 21-world target across 257 models, including an onto instance with overlapping edges, edges collapsing to the same target color set, and both binary and ternary multiplicities. In total: 180,031 pointwise cone-image checks. Run `node research/check-hyperedge-towers.mjs`. These finite checks test the decoder, not the general attainability theorem.
