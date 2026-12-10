# Hyperedge arity gives a descending hierarchy below the old upper bound

Original research note, 8 December 2026. The hyperedge bound and strict arity hierarchy are now included in Theorem 17 of the [revised paper](../mckinsey-paper-revised.tex). The initial exploratory Lean file proves structural lemmas only; the [integrated Lean development](../McKinsey/HyperedgeStrict.lean) treats the actual fixed points, substitutions, and strict bound.

## Statement

For every positive integer r let H_r be the logic of the finite hyperedge frames below with hyperedges of size at most r; let H_∞ allow every finite size. Then:

1. Every H_r and H_∞ is an attainable boxed theory over **every** atomic assignment. True possibilities have substitution witnesses of modal depth at most three.
2. H_1 = L_ω. For each r ≥ 1, H_{r+1} is strictly included in H_r, and H_∞ = ⋂_{r≥1} H_r, strictly below every H_r.
3. In fact H_2 is strictly included in K ∩ L_ω. Thus **Val_M ⊊ K ∩ L_ω unconditionally**, and the sequence H_2, H_3, … supplies successively stronger attainable upper bounds. This does not decide whether H_∞ equals Val_M or whether Val_M is attainable.

### Frames

Take a finite nonempty set X, a finite family E of distinct nonempty subsets of X, and integers m_e ≥ 2 for e ∈ E. A coordinate is (Y,H) with ∅ ≠ Y ⊆ X, H ⊆ E, and e ⊆ Y for all e ∈ H. Normally there is one world per coordinate. At (e,{e}) there are m_e mutually accessible copies. Accessibility is coordinatewise reverse inclusion, ignoring copy numbers. The endpoint for u is ({u},∅). The class is closed under cones and disjoint union of vertex data with an extra isolated vertex. It is harmless to allow m_e = 1 in a frame description: replacing it by two and collapsing those twins is a surjective bounded morphism, so the resulting class logic is unchanged. At rank one these are exactly the singleton-coordinate cluster frames of L_ω under H ↔ { {u} : u ∈ H }.

### Attainability

Write J for any of the indicated classes' logics and w = eval(J,a). First, every member of J is true under w. For each outermost box in a given valid formula whose body is not valid, choose a pointed countermodel and restrict it to its cone. Put these finitely many cones on disjoint vertex sets, take the union of their hyperedges and multiplicities, and add an isolated vertex. The resulting top is a new single world: assign its atoms according to a and retain each countermodel on its own generated cone. Its outermost boxes agree exactly with w; hence so does the whole formula. Since J is a validity logic it is substitution-closed. This proves the easy half of the McKinsey biconditional.

For the converse take B ∉ J, and a countermodel on a generated target cone, with B false at the top copy t₀. Use propositional partitions (A_i : i ∈ X) for colors, and (D⁽ᵉ⁾_j : j < m_e) for copy labels for each e. Each partition is exhaustive, disjoint, and has propositionally satisfiable cells. Use mutually fresh letters for the different partitions and the fresh flags g,m. Put P_i = ◇□A_i and R_i = m ∧ A_i. For each e use

    δ_e = g ∧ □(g → ⋀_{j<m_e} ◇(g ∧ D⁽ᵉ⁾_j))
    U_e = □(⋁_{i∈e} A_i)
          ∧ □⋀_{i∈e}(R_i → □A_i)
          ∧ □(g → ⋀_{i∈e}◇R_i)
    Q_e = ◇(δ_e ∧ U_e).

The first conjunct of U_e is important: source edges can be wider than their targets. The published two-vertex argument that both represented colors already exhaust the source edge does not extend without a replacement.

In an arbitrary model on a source frame, let c(u) be the cell at the endpoint for u. The colors c[Y] are exactly the positive P_i at (Y,H): a permanent color forces that color at a reachable endpoint, and conversely an endpoint is permanent. A source edge h *represents* e when at its elementary coordinate (h,{h}): there is a g-copy in every label cell D⁽ᵉ⁾_j, no point strictly below that coordinate satisfies g, and U_e holds at the copies. U_e is constant across copies and persists to all successors. Representation implies c[h] = e. Indeed the first boxed conjunct excludes any endpoint outside e. For each i ∈ e, a g-copy sees an R_i-world; by reliability every endpoint below that world is A_i, and it has at least one endpoint. Thus a source edge cannot represent two distinct target edges.

**Detection:** Q_e holds at (Y,H) iff an h ∈ H represents e. In the forward direction choose a witness of δ_e ∧ U_e, then a minimal coordinate with a g-world in its cone. The boxed recurrence at that g-world yields mutually accessible g-copies realizing all m_e labels, since a strict successor cannot be guarded. As m_e ≥ 2 this must be an elementary source-edge coordinate. It inherits U_e. Conversely at a representing coordinate pick any guarded copy. All its guarded successors are at the same coordinate and see a guarded copy in every cell. This witnesses Q_e.

**Map:** Send a world z at (Y,H) to the coordinate (c[Y], {e : some h ∈ H represents e}). If that is an elementary target coordinate for e, use the unique D⁽ᵉ⁾-label at z to select its target copy; otherwise the target point is unique. The image is a valid coordinate since c[h] = e. Forth is immediate. For back, given a target successor at (Z,F), choose one h_e ∈ H representing each e ∈ F. For each color i of Z not already covered by ⋃F choose a vertex u_i ∈ Y of that color. Set H' = {h_e : e ∈ F} and Y' = ⋃H' ∪ {u_i : i ∈ Z ∖ ⋃F}. Then c[Y']=Z, Y' is nonempty, and the edges represented in H' are **exactly** F. Thus (Y',H') realizes the requested coordinate. If (Z,F)=(e,{e}), this construction gives (Y',H')=(h_e,{h_e}), not a larger coordinate: choose its guarded copy bearing the desired target label. This proves back also when different source hyperedges overlap or collapse to the same colored edge.

**Substitution:** Each fiber χ_t is defined by the complete positive/negative P_i,Q_e pattern and, for an elementary target coordinate, the appropriate propositional label. Replace each letter p of B by the disjunction of the fibers whose target worlds satisfy p, with the empty disjunction interpreted as ⊥. The bounded-morphism conditions give N,z ⊨ σB iff M,f(z) ⊨ B by induction in every source model. Hence χ_{t₀} → ¬σB ∈ J.

At the canonical root, every P_i is true because a singleton model realizes A_i permanently. Every Q_e is true because there exists an allowed one-edge model on e with m_e copies: set all its worlds to colors in e and color its endpoints bijectively by e, mark just the endpoints with m, guard just the elementary copies with g, and give those copies all m_e labels. This realizes δ_e ∧ U_e, so its possibility is true at w by the definition of w and class validity. At a duplicated target top, number t₀ by whichever propositional label a makes true. Its fiber has only the positive color and edge tests, and possibly that label; therefore w(χ_{t₀}) is true, so w(σB) is false. This proves attainability, including for H_∞: every individual target uses only finitely many labels. U_e and δ_e have depth at most two, hence fibers and replacements have depth at most three. Apply the false-instance argument to ¬B for the possibility formulation.

### Separators

For r≥1 take a propositional partition (C_i : i ≤ r) of r+1 nonempty cells, and D = ⋀_{i≤r}◇□C_i. Write δ₂(G,b) for G ∧ □(G → (◇(G ∧ b) ∧ ◇(G ∧ ¬b))). Then

    ¬δ₂(s ∧ D,b) ∈ H_r ∖ H_{r+1}.

A minimal guarded coordinate witnessing the cycle would have distinct guarded copies and r+1 distinct endpoint colors. In H_r its elementary edge has at most r vertices. For failure in H_{r+1}, take one (r+1)-vertex edge with two copies; give its endpoints the distinct colors, guard exactly the copies with s, and make b distinguish them. Nesting of the frame classes now gives strictness. Every finite hypergraph has bounded arity, so H_∞ is the indicated intersection; strictness from every H_r follows by inclusion in H_{r+1}.

For the stricter old upper bound let C = ◇□p ∧ ◇□¬p and let δ₃(G) use three disjoint propositional labels in the recurrence, as above. Put Ψ = ¬δ₃(s ∧ C). Every K-frame validates Ψ since it has at most two copies per coordinate. Every L_ω-frame validates Ψ since a duplicated coordinate sees only one endpoint color there. But the single two-vertex edge with **three** copies falsifies Ψ: color the two endpoints oppositely, set s only on the copies, and give the copies different labels. Since the hyperedge class of rank two includes binary edge frames and (up to the twin collapse) all singleton-cluster frames, H_2 ⊊ K ∩ L_ω. In particular Ψ belongs to the intersection but not to external validity. This argument does not use, or assume, attainability of external validity.

### Medvedev fragment

Every H_r and H_∞ agrees with Med on the whole boxed-atom fragment, hence is another modal companion of Medvedev intuitionistic logic. To see the nontrivial inclusion, collapse mutually accessible twins to the coordinate skeleton. The truth of □p in an arbitrary model is persistent and constant across twins. Make its value the new value of p on the skeleton; induction shows that evaluating A there reproduces A[□p/p] on the frame. This new atomic valuation is persistent, so adding the boxes on atoms back does not change the result.

The skeleton is a bounded-morphic image of a finite Medvedev frame. Use one free token for each vertex and, disjointly for each edge h, a block B_h with two tokens of color i for *each* i ∈ h. Map every nonempty set S of tokens to (colors(S), {h : B_h ⊆ S}). The full set reaches the top. For back to (Z,F) below the image of S, keep all blocks for F and one available S-token of each remaining color in Z. No unrequested block is accidentally completed: the blocks are disjoint and the extra tokens number at most one per color, whereas each nonempty block needs two of every one of its colors. Pull persistent atomic values back by this bounded morphism. This transfers any boxed-atom counterexample to a finite Medvedev frame. The reverse inclusion on validities follows because each hyperedge class includes the edgeless Medvedev frames. In particular, the Gödel–Tarski translation agrees across these logics: translated atoms are boxed, so every translation belongs to the boxed-atom fragment, as in Proposition 12 of the pinned paper. The frame classes have effective finite enumerations. Using the same cited Π₁⁰-hardness of intuitionistic Medvedev logic as Corollary 13 of the paper, each H_r and H_∞ is Π₁⁰-complete under computable many-one reductions. This corollary is a manuscript argument, not a claim about the scope of the Lean checks.

### Verification boundary

The original [standalone Lean model](HyperedgeArity.lean) checks the coordinate map and guarded detection; the [finite differential test](check_hyperedge_arity.py) is a regression test. Neither was used as a substitute for a general proof. The integrated development now covers [finite-rank attainability and depth](../McKinsey/HyperedgeWitness.lean), [strict rank separation](../McKinsey/HyperedgeArityChain.lean), [the unbounded fixed point](../McKinsey/HyperedgeLimit.lean), and [the explicit unconditional bound](../McKinsey/HyperedgeStrict.lean). Run `lake --wfail build` and `lake env lean Audit.lean`; the original experiments may still be run separately with `lake env lean research/HyperedgeArity.lean` and `python3 research/check_hyperedge_arity.py`. The Medvedev-fragment and complexity extensions in this note are not claimed as Lean results on these hyperedge frames.
