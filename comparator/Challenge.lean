import Mathlib
/-!
# List coloring and enumerative chromatic-choosability — the challenge statements

The statement surface of the `graph_coloring` development, a formalization of

> Radoslav Kirov and Ramin Naimi, *List coloring and `n`-monophilic graphs*,
> Ars Combinatoria (arXiv:1004.5183).

Everything is stated exactly as in the library; proofs and two decidability instances are
`sorry`, so "declaration uses `sorry`" is expected.  The comparator checks these statements
against `Submission.lean`, which imports the library; `config.json` lists what is claimed.
-/

open Finset

universe u

namespace SimpleGraph

/-! ### 1. Colouring a graph

`col(G, L)` counts the proper colourings that draw each vertex's colour from its own finite list
`L v`; `col(G, n)` is the special case where every list is the palette `{0, …, n-1}`.  Every claim
below is a statement about these two counts.
-/

/-- A **list assignment** for a graph on `V` gives each vertex a finite set of allowed colors. -/
abbrev ListAssignment (V : Type u) : Type u := V → Finset ℕ

/-- The constant list assignment sending every vertex to `{0, 1, …, n-1}`; the paper's `[n]`. -/
def constList (V : Type u) (n : ℕ) : ListAssignment V := fun _ => range n

/-- `f` is a proper coloring of `G`: adjacent vertices get distinct colors. -/
def IsProperColoring {V : Type*} (G : SimpleGraph V) (f : V → ℕ) : Prop :=
  ∀ ⦃v w⦄, G.Adj v w → f v ≠ f w

/-- Unlisted: only so that `colorings` can be written as a `Finset.filter`. -/
instance instDecidableIsProperColoring {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [Fintype V] (f : V → ℕ) : Decidable (G.IsProperColoring f) := by
  unfold IsProperColoring; infer_instance

/-- The finset of proper colorings of `G` drawn from the lists `L`. -/
def colorings {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : ListAssignment V) : Finset (V → ℕ) :=
  (Fintype.piFinset L).filter G.IsProperColoring

/-- `col(G, L)`: the number of proper colorings of `G` from the list assignment `L`. -/
def col {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : ListAssignment V) : ℕ := (G.colorings L).card

/-- `col(G, n)`: the number of proper colorings of `G` from the constant list `{0, …, n-1}`. -/
def colConst {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (n : ℕ) : ℕ := G.col (constList V n)

/-! ### 2. The chromatic polynomial

Defined by the Whitney subset expansion `∑_{S ⊆ E(G)} (-1)^{|S|} X^{c(S)}`, where `c(S)` counts
the connected components of the spanning subgraph with edge set `S`; the claim is that evaluating
it at `n` returns `col(G, n)`. -/

/-- Adjacency in `fromEdgeSet S` is decidable when `S` comes from a `Finset` of edges. -/
instance decidableRelFromEdgeSetCoe {V : Type*} [DecidableEq V] (S : Finset (Sym2 V)) :
    DecidableRel (fromEdgeSet (S : Set (Sym2 V))).Adj := sorry

/-- `c(S)`: the number of connected components of the spanning subgraph of `V` whose edges are
exactly the non-loop elements of `S`. -/
def compCount {V : Type*} [Fintype V] [DecidableEq V] (S : Finset (Sym2 V)) : ℕ :=
  Fintype.card (fromEdgeSet (S : Set (Sym2 V))).ConnectedComponent

/-- The **chromatic polynomial** of `G`, defined by the Whitney subset expansion
`∑_{S ⊆ E(G)} (-1)^{|S|} X^{c(S)}`. -/
noncomputable def chromaticPolynomial {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Polynomial ℤ :=
  ∑ S ∈ G.edgeFinset.powerset, (-1) ^ #S * Polynomial.X ^ compCount S

/-- **Evaluation of the chromatic polynomial counts colorings.** -/
theorem eval_chromaticPolynomial {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (n : ℕ) :
    (G.chromaticPolynomial).eval (n : ℤ) = (G.colConst n : ℤ) := sorry

/-! ### 3. Lists instead of a palette

`G` is **`n`-choosable** if every `n`-list assignment admits a colouring, and **enumeratively
chromatic-choosable at `n`** if the constant assignment *minimizes* the number of colourings — the
paper's subject, claimed below to be exactly the condition `P_ℓ(G, n) = P(G, n)`.  Two
separations are claimed after it: the regime `χ(G) ≤ n < χ_ℓ(G)` is nonempty (Erdős–Rubin–Taylor),
and above `χ_ℓ` the property still fails for some graph at every `k ≥ 2` (the paper's §5).
-/

/-- An **`n`-list assignment** gives every vertex a list of exactly `n` colors. -/
def IsNListAssignment {V : Type*} (L : ListAssignment V) (n : ℕ) : Prop := ∀ v, (L v).card = n

/-- `G` is **`n`-choosable** if it admits a coloring from every `n`-list assignment. -/
def Choosable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (n : ℕ) : Prop :=
  ∀ L : ListAssignment V, IsNListAssignment L n → 0 < G.col L

/-- `G` is **enumeratively chromatic-choosable at `n`** when the number of list colorings is
minimized by the constant list assignment, among all assignments of lists of size `n`. -/
def ECCAt {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (n : ℕ) : Prop :=
  ∀ L : ListAssignment V, IsNListAssignment L n → G.colConst n ≤ G.col L

/-- `G` is **enumeratively chromatic-choosable** when it is enumeratively chromatic-choosable at
every `n`.  Below `χ(G)` the pointwise property is vacuous, so quantifying over all `n` rather
than over `n ≥ χ(G)` costs nothing. -/
def ECC {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ n, G.ECCAt n

/-- The set of coloring counts achievable by `n`-list assignments. -/
def colCounts {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (n : ℕ) : Set ℕ := {c | ∃ L : ListAssignment V, IsNListAssignment L n ∧ G.col L = c}

/-- **The list color function** `P_ℓ(G, n)`: the least number of colorings achievable by any
`n`-list assignment. -/
noncomputable def listColorFunction {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (n : ℕ) : ℕ := sInf (G.colCounts n)

/-- **`P_ℓ(G, n) = P(G, n)` with a genuine polynomial on the right.** -/
theorem ecc_iff_listColorFunction_eq_eval {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (n : ℕ) :
    G.ECCAt n ↔ (G.listColorFunction n : ℤ) = (G.chromaticPolynomial).eval (n : ℤ) := sorry

end SimpleGraph

namespace SimpleGraph.ERT

/-- Adjacency in a complete bipartite graph is decidable. -/
instance instDecidableRelCompleteBipartiteAdj (V W : Type*) :
    DecidableRel (completeBipartiteGraph V W).Adj := sorry

/-- `K_{n,nⁿ}`, the complete bipartite graph whose right side is indexed by the functions
`Fin n → Fin n`. -/
abbrev K (n : ℕ) : SimpleGraph (Fin n ⊕ (Fin n → Fin n)) :=
  completeBipartiteGraph (Fin n) (Fin n → Fin n)

/-- `K_{n,nⁿ}` is **not** `n`-choosable, witnessed by `L₀`. -/
theorem not_choosable (n : ℕ) : ¬ (K n).Choosable n := sorry

/-- `K_{n,nⁿ}` is `n`-colorable once `2 ≤ n`.  Together with `not_choosable` this is the
Erdős–Rubin–Taylor separation: `χ(K_{n,nⁿ}) ≤ n < χ_ℓ(K_{n,nⁿ})`. -/
theorem colorable (n : ℕ) (hn : 2 ≤ n) : (K n).Colorable n := sorry

end SimpleGraph.ERT

namespace SimpleGraph.KN5

/-- **Kirov–Naimi, §5.**  For every `k ≥ 2` there is a graph that is `k`-choosable but not
enumeratively chromatic-choosable at `k`. -/
theorem exists_choosable_not_ecc_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    ∃ (V : Type) (iF : Fintype V) (iD : DecidableEq V) (G : SimpleGraph V)
      (iA : DecidableRel G.Adj), @Choosable V iF iD G iA k ∧ ¬ @ECCAt V iF iD G iA k := sorry

end SimpleGraph.KN5

namespace SimpleGraph

/-! ### 4. Chordal graphs and Kostochka–Sidorenko

Coning over a clique preserves enumerative chromatic-choosability (Kirov–Naimi's Lemma 1), and a
finite graph is built from nothing by such attachments exactly when it is **chordal** — Dirac's
theorem, proved in the library — which is what lets Kostochka–Sidorenko be claimed in its own
terms.
-/

/-- **A chordal graph.** Every cycle of length at least `4` has a chord: an edge of the graph
joining two vertices of the cycle which is not itself an edge of the cycle.  Phrased through
Mathlib's `SimpleGraph.Walk.IsChordless`. -/
def IsChordal {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ {u : V} (c : G.Walk u u), c.IsCycle → 4 ≤ c.length → ¬ c.IsChordless

/-- **The Kostochka–Sidorenko theorem.** *Every chordal graph is enumeratively
chromatic-choosable at `n`, for every `n`.* -/
theorem ecc_of_isChordal {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.IsChordal) (n : ℕ) : G.ECCAt n := sorry

/-! ### 5. Theorem 1: every cycle is enumeratively chromatic-choosable at `n`

The paper's main theorem, claimed on Mathlib's `SimpleGraph.cycleGraph` so that the statement
involves no construction of this development.  The two pendant attachments below are §6's
vocabulary: iterated, they grow a core back into a graph, and `addPendantPair` over a cycle
builds the theta graph.
-/

/-- **Theorem 1 of Kirov–Naimi: every cycle is enumeratively chromatic-choosable at `n`, for
every `n ≥ 2`.**  `cycleGraph n` is Mathlib's cycle graph on `n` vertices. -/
theorem ecc_cycleGraph_of_three_le {n m : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).ECCAt (m + 2) := sorry

/-- Adjacency for `G` with a new vertex `none` joined to `v` alone. -/
def addPendantAdj {V : Type*} (G : SimpleGraph V) (v : V) : Option V → Option V → Prop
  | none, none => False
  | none, some b => b = v
  | some a, none => a = v
  | some a, some b => G.Adj a b

/-- `G` with one new pendant vertex `none`, attached to `v`. -/
def addPendant {V : Type*} (G : SimpleGraph V) (v : V) : SimpleGraph (Option V) where
  Adj := G.addPendantAdj v
  symm := ⟨by rintro (_ | a) (_ | b) h <;> simp_all [addPendantAdj, G.adj_comm]⟩
  loopless := ⟨by rintro (_ | a) h <;> simp_all [addPendantAdj]⟩

/-- Unlisted: only so that `pathG` of §11 has decidable adjacency. Verbatim from the library, so
that the auto-generated name matches. -/
instance {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    DecidableRel (G.addPendant v).Adj := fun a b =>
  match a, b with
  | none, none => inferInstanceAs (Decidable False)
  | none, some b => inferInstanceAs (Decidable (b = v))
  | some a, none => inferInstanceAs (Decidable (a = v))
  | some a, some b => inferInstanceAs (Decidable (G.Adj a b))

/-- Adjacency for `G` with a new vertex `none` joined to both `u` and `v` (and nothing else). -/
def addPendantPairAdj {V : Type*} (G : SimpleGraph V) (u v : V) : Option V → Option V → Prop
  | none, none => False
  | none, some b => b = u ∨ b = v
  | some a, none => a = u ∨ a = v
  | some a, some b => G.Adj a b

/-- `G` with one new vertex `none`, joined to both `u` and `v`. -/
def addPendantPair {V : Type*} (G : SimpleGraph V) (u v : V) : SimpleGraph (Option V) where
  Adj := G.addPendantPairAdj u v
  symm := ⟨by rintro (_ | a) (_ | b) h <;> simp_all [addPendantPairAdj, G.adj_comm]⟩
  loopless := ⟨by rintro (_ | a) h <;> simp_all [addPendantPairAdj]⟩

instance instDecidableRelAddPendantPair {V : Type*} (G : SimpleGraph V) [DecidableEq V]
    [DecidableRel G.Adj] (u v : V) : DecidableRel (G.addPendantPair u v).Adj := fun a b =>
  match a, b with
  | none, none => inferInstanceAs (Decidable False)
  | none, some b => inferInstanceAs (Decidable (b = u ∨ b = v))
  | some a, none => inferInstanceAs (Decidable (a = u ∨ a = v))
  | some a, some b => inferInstanceAs (Decidable (G.Adj a b))

/-! ### 6. `2`-choosability: Rubin's theorem

Choosability is unchanged by attaching or removing pendant vertices, so a connected graph may be
replaced by its **core**: the graph of which it is a `pendantTower`.  `CoreIs` spells that out,
and `CoreIsVertex`, `CoreIsEvenCycle`, `CoreIsTheta` are the three cases Rubin's theorem names —
a single vertex is `⊥` on `Fin 1`, a cycle is Mathlib's `cycleGraph`, and `θ_{2,2,2m}` is
`thetaGraph m`, the cycle `C_{2m+2}` with one extra vertex attached to `0` and `2`.  Rubin's
theorem is proved in this development and claimed in full, both directions.
-/

/-- The vertex type of `G` after `k` successive pendant attachments: `V` with `k` extra points. -/
def TowerV (V : Type u) : ℕ → Type u
  | 0 => V
  | k + 1 => Option (TowerV V k)

/-- The data specifying a tower of `k` pendant attachments: for each step, the already-existing
vertex at which the new pendant vertex is attached. -/
def TowerData (V : Type u) : ℕ → Type u
  | 0 => PUnit
  | k + 1 => TowerData V k × TowerV V k

/-- **A tower of pendant attachments.** `pendantTower G k d` is the graph obtained from `G` by
attaching `k` pendant vertices one after another, the `i`-th of them at the vertex recorded in `d`
(which may itself be one of the earlier new vertices). -/
def pendantTower {V : Type u} (G : SimpleGraph V) :
    (k : ℕ) → TowerData V k → SimpleGraph (TowerV V k)
  | 0, _ => G
  | k + 1, d => (pendantTower G k d.1).addPendant d.2

/-- **The core of `G` is `H`**: `G` is `H` with a finite tower of pendant vertices attached — the
reverse reading of "delete degree-one vertices until none remain".  Up to isomorphism, because the
tower lives on its own vertex type. -/
def CoreIs {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W) [DecidableRel H.Adj] : Prop :=
  ∃ (k : ℕ) (d : TowerData W k), Nonempty (G ≃g pendantTower H k d)

/-- `G` **contains** a copy of `K`: an injection of the vertices of `K` into those of `G` carrying
edges to edges. Only a *subgraph* is asked for, not an induced one, which is all that a
choosability argument ever needs. -/
def Contains {V W : Type*} (G : SimpleGraph V) (K : SimpleGraph W) : Prop :=
  ∃ f : W → V, Function.Injective f ∧ ∀ a b, K.Adj a b → G.Adj (f a) (f b)

/-- `θ_{2,2,2m}`, on Mathlib's cycle graph: the cycle `C_{2m+2}` together with one extra vertex
joined to `0` and `2`, which lie at distance two on the cycle.  The three arms between the branch
vertices `some 0` and `some 2` have lengths `2`, `2` and `2m`. -/
def thetaGraph (m : ℕ) : SimpleGraph (Option (Fin (2 * m + 2))) :=
  (cycleGraph (2 * m + 2)).addPendantPair 0 2

instance instDecidableRelThetaGraph (m : ℕ) : DecidableRel (thetaGraph m).Adj :=
  inferInstanceAs (DecidableRel ((cycleGraph (2 * m + 2)).addPendantPair 0 2).Adj)

/-- **The core of `G` is a single vertex**: Mathlib's `⊥` on `Fin 1`.  Equivalently, `G` is a
tree.  First alternative of Rubin's theorem, and of Theorem 2. -/
def CoreIsVertex {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Prop := CoreIs G (⊥ : SimpleGraph (Fin 1))

/-- **The core of `G` is an even cycle.**  Second alternative of Rubin's theorem. -/
def CoreIsEvenCycle {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Prop := ∃ n, Even n ∧ 4 ≤ n ∧ CoreIs G (cycleGraph n)

/-- **The core of `G` is `θ_{2,2,2m}` for some `m ≥ 1`.**  Third alternative of Rubin's
theorem. -/
def CoreIsTheta {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Prop := ∃ m, 1 ≤ m ∧ CoreIs G (thetaGraph m)

/-- **Rubin's theorem.**

> A connected graph is `2`-choosable iff its core is a single vertex, an even cycle, or
> `θ_{2,2,2m}` for some `m ≥ 1`.

A. L. Rubin, in Erdős–Rubin–Taylor, *Choosability in graphs*, Congr. Numer. **26** (1980),
125–157.  The paper cites it; this development proves it. -/
theorem rubinTheorem {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hconn : G.Connected) :
    G.Choosable 2 ↔ (CoreIsVertex G ∨ CoreIsEvenCycle G ∨ CoreIsTheta G) := sorry

/-! ### 7. Enumerative chromatic-choosability at `2`: Theorem 2

`K₂,₃ = θ_{2,2,2}` is enumeratively chromatic-choosable at `2` (Kirov–Naimi's Lemma 6) and
`θ_{2,2,2m}` with `m ≥ 2` is not; with §5's cycles, §4's chordal graphs and the core reduction
(Lemma 5), that turns §6's list into Theorem 2's.  Where Rubin says "even cycle", Theorem 2 says
"cycle": odd cycles qualify by not being `2`-colourable at all, which is the fourth alternative,
`HasOddCycle`.
-/

/-- **The core of `G` is a cycle**: Mathlib's `cycleGraph n`, a genuine cycle once `3 ≤ n`.
No parity restriction: Theorem 2 says "is a cycle", not "is an even cycle".  Second alternative
of Theorem 2. -/
def CoreIsCycle {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Prop := ∃ n, 3 ≤ n ∧ CoreIs G (cycleGraph n)

/-- **The core of `G` is `K₂,₃`**, which is `thetaGraph 1 = θ_{2,2,2}`.  Third alternative of
Theorem 2. -/
def CoreIsK23 {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Prop := CoreIs G (thetaGraph 1)

/-- **`G` contains an odd cycle**: a subgraph copy of `cycleGraph n` for an odd `n ≥ 3`.  Fourth
alternative of Theorem 2. -/
def HasOddCycle {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Prop := ∃ n, Odd n ∧ 3 ≤ n ∧ Contains G (cycleGraph n)

/-- **Theorem 2 of Kirov–Naimi, with no hypothesis beyond connectivity.**

> A connected graph is 2-monophilic iff its core is a single vertex, is a cycle, is `K₂,₃`, or
> contains an odd cycle.

The paper's wording; "2-monophilic" is `SimpleGraph.ECCAt G 2`.  Kirov–Naimi, Ars Combin. **124**
(2016), 329–340, Theorem 2.  Rubin's theorem, which the paper quotes, is claimed above. -/
theorem ecc_two_iff {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hconn : G.Connected) :
    G.ECCAt 2 ↔ CoreIsVertex G ∨ CoreIsCycle G ∨ CoreIsK23 G ∨ HasOddCycle G := sorry

/-! ### 8. Every graph, eventually

Donner's theorem.  The library proves more than is claimed: the explicit threshold
`n > 2^{|E(G)|}` suffices (`SimpleGraph.ecc_of_two_pow_lt`). -/

/-- **Donner's theorem (1992).** Every graph is enumeratively chromatic-choosable at `k` for all
sufficiently large `k`. -/
theorem exists_ecc_forall_ge {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ∃ N, ∀ k, N ≤ k → G.ECCAt k := sorry

end SimpleGraph

/-! ### 9. Cacti

Not from the paper.  The cactus classification is the result of the 2026-08 AI research
collaboration on this repository; source of record `ai_research_notes/FINAL_CACTI_ECC_HANDOFF.md`,
formalized in `Cacti/`.  A **cactus** is a connected graph in which any two cycles that share an
edge are the same cycle — equivalently, every block is an edge or a cycle.  Above `2` every cactus
is enumeratively chromatic-choosable; at `2` the property is an exact structural condition, and
that is the whole spectrum.
-/

namespace ListColoring

open SimpleGraph

/-- A **cactus**: a connected graph in which any two cycles sharing an edge coincide as edge
sets. -/
def IsCactus {V : Type} [DecidableEq V] (G : SimpleGraph V) : Prop :=
  G.Connected ∧
    ∀ ⦃u v : V⦄ (p : G.Walk u u) (q : G.Walk v v), p.IsCycle → q.IsCycle →
      ∀ e ∈ p.edges, e ∈ q.edges → p.edges.toFinset = q.edges.toFinset

/-- **At most one cycle**: any two cycles coincide as edge sets.  With connectivity this covers
trees (no cycles at all) and unicyclic graphs. -/
def HasAtMostOneCycle {V : Type} [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ∀ ⦃u v : V⦄ (p : G.Walk u u) (q : G.Walk v v), p.IsCycle → q.IsCycle →
    p.edges.toFinset = q.edges.toFinset

/-- **Every cactus is `k`-ECC for `k ≥ 3`** (handoff §5–§6).  Two cases behind one statement.
At `k ≥ 4` (UM-108) it is a block induction over the cut-vertex decomposition on the pair
invariant `A² ≤ x_c · x_d`, with the slack `k - 3 ≥ 1` paying for the weight peeling.  At `k = 3`
(UM-105) that invariant is false, so the induction carries GM dominance instead, and its cycle
blocks are the balanced core of an odd cycle (UM-025) and the full tensor capacity of an even one
(UM-104).  The library proves the two separately, as `isCactus_ecc_of_four_le` and
`isCactus_ecc_three`; only their union is claimed here. -/
theorem isCactus_ecc_of_three_le {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : 3 ≤ k) (hG : IsCactus G) : G.ECCAt k := sorry

/-- **The `k = 2` cactus classification** (handoff §3): a cactus is `2`-ECC iff it has at most one
cycle or contains an odd cycle — `SimpleGraph.HasOddCycle`, the same predicate §7's Theorem 2 is
stated with.  Routes through Theorem 2 and Rubin's theorem above. -/
theorem isCactus_ecc_two_iff {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : IsCactus G) :
    G.ECCAt 2 ↔ HasAtMostOneCycle G ∨ SimpleGraph.HasOddCycle G := sorry

/-- **The full cactus spectrum** (handoff Theorem A): a cactus is enumeratively
chromatic-choosable iff it has at most one cycle or contains an odd cycle.  Below `2` the property
is vacuous, at `2` it is the classification, and above it every cactus qualifies. -/
theorem isCactus_ecc_iff {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : IsCactus G) :
    G.ECC ↔ HasAtMostOneCycle G ∨ SimpleGraph.HasOddCycle G := sorry

end ListColoring

/-! ### 10. Non-persistence

Not from the paper, and not from this repository either.  Meiqiao Zhang and Fengming Dong,
*Non-persistence of equality between chromatic polynomials and list-color functions*,
arXiv:2608.19773 (20 August 2026), Theorem 6; formalized in `NonPersistence/`.

It answers, negatively, the question §6 of the source paper leaves open — *does
`col(G,k) = col(G,L)` for every `k`-list `L`, with `col(G,k) > 0`, force the same at `k+1`?*  In
the modern vocabulary, `ν(G) = τ(G)` is false in general.  The two claims below are Theorem 6
itself and the refutation it yields.
-/

namespace ZhangDong

open SimpleGraph

/-- **Kirov–Naimi 2016, §6, Question 2**, verbatim: *if a graph is `n`-colourable and
`n`-monophilic, is it necessarily `(n+1)`-monophilic?*  Stated as a proposition so that its
refutation is a theorem rather than a schema. -/
def Persistence : Prop :=
  ∀ (n : ℕ) {α : Type} [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
    G.Colorable n → G.ECCAt n → G.ECCAt (n + 1)

/-- **Zhang–Dong, Theorem 6.**  For every `k ≥ 3` and every bound `N` there is a graph on more
than `N` vertices that is `k`-colourable and enumeratively chromatic-choosable at `k`, but not at
`k + 1`.  Unboundedly many vertices, so infinitely many graphs — stated that way to avoid
quantifying over isomorphism classes. -/
theorem exists_ecc_not_ecc_succ (k : ℕ) (hk : 3 ≤ k) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      N < Fintype.card V ∧ G.Colorable k ∧ G.ECCAt k ∧ ¬ G.ECCAt (k + 1) := sorry

/-- **The answer to Question 2: no.**  Enumerative chromatic-choosability does not propagate from
`n` to `n + 1`, even for `n`-colourable graphs. -/
theorem not_persistence : ¬ Persistence := sorry

end ZhangDong

namespace SimpleGraph

/-- Adjacency in a Cartesian product is decidable when it is decidable in both factors and both
vertex types have decidable equality.  Mathlib does not supply this instance at the pinned
revision, and `ECCAt` cannot be stated for `G □ H` without it. -/
instance instDecidableRelBoxProd {α β : Type*} [DecidableEq α] [DecidableEq β]
    (G : SimpleGraph α) [DecidableRel G.Adj] (H : SimpleGraph β) [DecidableRel H.Adj] :
    DecidableRel (G □ H).Adj :=
  fun _ _ => decidable_of_iff' _ boxProd_adj

end SimpleGraph

/-! ### 11. Ladders

Not from the paper: a new theorem, proved in `Ladder/` of this repository.

`pathG m` is the path of *length* `m`, on `m + 1` vertices, so `pathG 1 □ pathG n` is the
`2 × (n+1)` grid — the ladder `P₂ □ P_{n+1}`.  Kirov–Naimi §6 Question 1 asks whether a Cartesian
product of two `n`-monophilic graphs is `n`-monophilic; paths are chordal, hence monophilic at
every list size, so a positive answer would give every rectangular grid.  The claims below settle
the height-two case unconditionally, and evaluate the count they are tight against.

`k ≥ 3` is sharp: the `2 × 3` grid is not `2`-monophilic.
-/

namespace ListColoring

open SimpleGraph

/-- The vertex type of the path of length `k`: `Unit` with `k` extra points. -/
def PathV : ℕ → Type
  | 0 => Unit
  | k + 1 => Option (PathV k)

/-- Written as an explicit `Nat.rec` term rather than by pattern matching: pattern matching would
compile to `Nat.brecOn` with an auxiliary matcher that Lean deduplicates across a module by shape,
so its name (and hence the instance's compiled body) would depend on which `ℕ`-recursive definition
came first in the file. The comparator (`comparator/Challenge.lean`) compares this body byte for
byte with the library's, and there `SimpleGraph.TowerV` precedes `PathV`. -/
instance instDecidableEqPathV : (k : ℕ) → DecidableEq (PathV k) := fun k =>
  Nat.rec (motive := fun k => DecidableEq (PathV k)) (inferInstanceAs (DecidableEq Unit))
    (fun k ih => letI := ih; inferInstanceAs (DecidableEq (Option (PathV k)))) k

/-- Explicit `Nat.rec` for the same reason as `instDecidableEqPathV`. -/
instance instFintypePathV : (k : ℕ) → Fintype (PathV k) := fun k =>
  Nat.rec (motive := fun k => Fintype (PathV k)) (inferInstanceAs (Fintype Unit))
    (fun k ih => letI := ih; inferInstanceAs (Fintype (Option (PathV k)))) k

/-- The terminal vertex of `pathG k` that was attached last. -/
def pathEnd : (k : ℕ) → PathV k
  | 0 => ()
  | _ + 1 => none

/-- The path of length `k`: `k + 1` vertices in a row. -/
def pathG : (k : ℕ) → SimpleGraph (PathV k)
  | 0 => ⊥
  | k + 1 => (pathG k).addPendant (pathEnd k)

instance instDecidableRelPathG : (k : ℕ) → DecidableRel (pathG k).Adj
  | 0 => fun _ _ => inferInstanceAs (Decidable False)
  | k + 1 =>
      letI := instDecidableEqPathV k
      letI := instDecidableRelPathG k
      inferInstanceAs (DecidableRel ((pathG k).addPendant (pathEnd k)).Adj)

/-- **Ladders are `k`-monophilic for every `k ≥ 3`.**  No assignment of `k`-element lists to the
`2 × (n+1)` grid admits fewer colourings than the constant assignment does.  The height-two case
of Kirov–Naimi §6 Question 1 for paths, proved rather than assumed. -/
theorem ecc_boxProd_pathG_one {k : ℕ} (hk : 3 ≤ k) (n : ℕ) : (pathG 1 □ pathG n).ECCAt k := sorry

/-- **The count height-three grids are tight against:**
`P(P₂ □ P_{n+1}, k) = k(k-1)(k² - 3k + 3)ⁿ`.  The transfer eigenvalue `k² - 3k + 3` is the number
of ways to extend a rung `(a,b)` with `a ≠ b` to the next one. -/
theorem colConst_boxProd_pathG_one {k : ℕ} (hk : 3 ≤ k) (n : ℕ) :
    (pathG 1 □ pathG n).colConst k = k * (k - 1) * (k * k - 3 * k + 3) ^ n := sorry

end ListColoring

namespace Grid3

/-- Uniform successors of a height-three state with distinct top and bottom colours. -/
def ene (k : ℕ) : ℕ := (k - 1) * (k - 2) ^ 2 + 2 * (k - 2)

/-- Uniform `eq` successors of such a state. -/
def gam (k : ℕ) : ℕ := (k - 2) ^ 2 + 1

/-- The extra `eq` successors of an `eq` state. -/
def del (k : ℕ) : ℕ := k - 2

mutual
/-- The uniform `i`-column future count of a state with distinct top and bottom colours. -/
def Fne (k : ℕ) : ℕ → ℕ
  | 0 => 1
  | i + 1 => ene k * Fne k i + gam k * Dp k i
/-- The excess future count of a state with equal top and bottom colours. -/
def Dp (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => Fne k i + del k * Dp k i
end

end Grid3

namespace ListColoring

open SimpleGraph

/-- **The count height-three grids are tight against:**
`P(P₃ □ P_{n+1}, k) = Fne k n · k(k-1)² + Dp k n · k(k-1)` — `12, 54, 246, 1122, 5118, …` at
`k = 3`. -/
theorem colConst_boxProd_pathG_two {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    (pathG 2 □ pathG n).colConst k
      = Grid3.Fne k n * (k * (k - 1) ^ 2) + Grid3.Dp k n * (k * (k - 1)) := sorry

/-- **Height-three grids are `k`-monophilic for every `k ≥ 3`.**  The `k = 3` case is the entropy
(Parry–Rényi) certificate: 22,157 kernel-checked seam records (one per row-reflection orbit of
the 43,736 maximal seam keys) and their enumeration completeness,
the canonicalization of an arbitrary three-list assignment onto those records, the symbolic
uniform-to-uniform seam, and the Markov-chain entropy bound. `k = 4` needs two columns of lookback
and a family of LP certificates over the Venn atoms of five lists; `k ≥ 5` one column. -/
theorem ecc_boxProd_pathG_two_of_three {k : ℕ} (hk : 3 ≤ k) (n : ℕ) :
    (pathG 2 □ pathG n).ECCAt k := sorry

end ListColoring

/-! ### 13. Maximum-degree-four graphs at list sizes at least sixteen

The proof is in `GridGen/PeelDegree.lean`: the degree-sensitive induction (deletion ratios only at
vertices that have lost a neighbour) with the neighbour-pair refinement at `k = 16`, both proposed
by Codex (OpenAI). It improves the threshold of 20 from the plain parity certificate.
-/

namespace SimpleGraph

/-- Every finite simple graph of maximum degree at most four is ECC at every list size
at least 16. -/
theorem eccAt_of_degree_le_four_sixteen {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ 4) {k : ℕ} (hk : 16 ≤ k) : G.ECCAt k := sorry

end SimpleGraph

/-! ### 14. Uniform ECC threshold linear in maximum degree

The proofs are in `GridGen/MaximumDegree.lean`, `GridGen/PeelDegree.lean` and
`GridGen/PolymerStability.lean`; no restriction on graph order, connectedness (except in the
equality case), or maximum degree is assumed. The integer inequality is exact.
-/

namespace SimpleGraph

/-- Every finite simple graph of degree at most D is k-ECC when k ≥ ceil(5.67D). -/
theorem eccAt_of_degree_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {D k : ℕ}
    (hdeg : ∀ v, G.degree v ≤ D) (hk : 567 * D ≤ 100 * k) : G.ECCAt k := sorry

/-- The bound in terms of the graph's actual maximum degree. -/
theorem eccAt_of_maxDegree_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hk : 567 * G.maxDegree ≤ 100 * k) : G.ECCAt k := sorry

/-- Every finite subcubic graph is ECC at every list size at least 11. The proof is in
`GridGen/PeelDegree.lean`, by the degree-sensitive form of the certificate theorem above. -/
theorem eccAt_of_degree_le_three_eleven {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ 3) {k : ℕ}
    (hk : 11 ≤ k) : G.ECCAt k := sorry

/-- The equality case at the uniform threshold: on a connected graph, a `k`-list assignment
attains the constant-list count exactly when all its lists are equal. The proof is in
`GridGen/PolymerStability.lean`. -/
theorem col_eq_colConst_iff_constant_of_degree_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {D k : ℕ}
    (hdeg : ∀ v, G.degree v ≤ D) (hk : 567 * D ≤ 100 * k)
    (hG : G.Connected) {L : ListAssignment V} (hL : IsNListAssignment L k) :
    G.col L = G.colConst k ↔ ∃ s : Finset ℕ, ∀ v, L v = s := sorry

end SimpleGraph

namespace SimpleGraph

/-- Adjacency in a complete bipartite graph is decidable (`ListColoring/K23.lean`). The library
has this instance besides `ERT.instDecidableRelCompleteBipartiteAdj`, and elaborates §15 and §16
through it; declaring it here, after §§1–14, makes the challenge statements use the same one. -/
instance instDecidableRelCompleteBipartiteGraphAdj (V W : Type*) :
    DecidableRel (completeBipartiteGraph V W).Adj := sorry

end SimpleGraph

/-! ### 15. The complete bipartite graphs `K₂,ₙ` at list sizes three, four and five

Kaul et al. (Involve 16 (2023), Theorem 7) prove `K₂,ₙ` ECC at three for `n ≤ 10` and not for
`n ≥ 12`, at four for `n ≤ 24` and not for `n ≥ 27`, and at five exactly for `n ≤ 43`, leaving
`K₂,₁₁` at three and `K₂,₂₅`, `K₂,₂₆` at four open. The proofs are in `TwoDegenerate/`: an explicit
four-list assignment on `K₂,₂₆` (`Counterexample.lean`), and in `K2n/` a reduction of every list
assignment to kernel-checked AM–GM certificates for the positive side and an induction over their
Lemma 11 family for the negative side.
-/

namespace SimpleGraph.TwoDegenerate.K2_26

/-- `K₂,₂₆` is not enumeratively chromatic-choosable at four. -/
theorem not_eccAt_four : ¬ (completeBipartiteGraph (Fin 2) (Fin 26)).ECCAt 4 := sorry

end SimpleGraph.TwoDegenerate.K2_26

namespace SimpleGraph.TwoDegenerate.K2_25

/-- `K₂,₂₅` is enumeratively chromatic-choosable at four. -/
theorem eccAt_four : (completeBipartiteGraph (Fin 2) (Fin 25)).ECCAt 4 := sorry

end SimpleGraph.TwoDegenerate.K2_25

namespace SimpleGraph.TwoDegenerate

/-- `K₂,ₙ` is ECC at three exactly when `n ≤ 11`. -/
theorem completeBipartite_two_eccAt_three_iff (n : ℕ) :
    (completeBipartiteGraph (Fin 2) (Fin n)).ECCAt 3 ↔ n ≤ 11 := sorry

/-- `K₂,ₙ` is ECC at four exactly when `n ≤ 25`. -/
theorem completeBipartite_two_eccAt_four_iff (n : ℕ) :
    (completeBipartiteGraph (Fin 2) (Fin n)).ECCAt 4 ↔ n ≤ 25 := sorry

/-- `K₂,ₙ` is ECC at five exactly when `n ≤ 43`. -/
theorem completeBipartite_two_eccAt_five_iff (n : ℕ) :
    (completeBipartiteGraph (Fin 2) (Fin n)).ECCAt 5 ↔ n ≤ 43 := sorry

end SimpleGraph.TwoDegenerate

/-! ### 16. `τ(K₂,ₙ) = O(√n)`

Kaul, Kumar, Mudrock, Rewers, Shin and To (arXiv:2202.03431, Theorem 4) prove
`τ(K₂,ₗ) - χ_ℓ(K₂,ₗ) ≥ C √l` and conjecture `τ(K₂,ₗ) = Θ(√l)` (their Conjecture 5). The upper
bound is proved in `TwoDegenerate/K2nSqrt/`: `K₂,ₙ` is ECC at every `k ≥ 300` with `n ≤ k²`, by
class AM–GM over the hub-colour pairs and a four-regime real inequality.
-/

namespace SimpleGraph.TwoDegenerate.K2nSqrt

/-- `K₂,ₙ` is ECC at every `k ≥ 300` with `n ≤ k²`. -/
theorem completeBipartite_two_eccAt_of_sq_le {k n : ℕ} (hk : 300 ≤ k) (hn : n ≤ k ^ 2) :
    (completeBipartiteGraph (Fin 2) (Fin n)).ECCAt k := sorry

/-- `τ(K₂,ₙ) ≤ max 300 (⌊√n⌋ + 1)`. -/
theorem completeBipartite_two_eccAt_of_sqrt_lt {k n : ℕ} (hk : 300 ≤ k) (hkn : Nat.sqrt n < k) :
    (completeBipartiteGraph (Fin 2) (Fin n)).ECCAt k := sorry

end SimpleGraph.TwoDegenerate.K2nSqrt

/-! ### 17. Height-four grids at list sizes at least four

Kirov–Naimi's Question 1 asks whether every grid is ECC at every list size. Proved in
`GridGen/Four/` for the `4 × (n+1)` grids at every `k ≥ 4`: a seam inequality between consecutive
columns for `k = 5` and `k = 6`, fed to GridGen's telescoping, and §18's `k ≥ 7` below; at `k = 4`
a two-column lookback with an invariant cone and a classification of four bad list patterns.
-/

namespace GridGen.Four

open SimpleGraph ListColoring
open scoped SimpleGraph

/-- Every `4 × (n+1)` grid is ECC at every list size at least four. -/
theorem ecc_boxProd_pathG_three {k : ℕ} (hk : 4 ≤ k) (n : ℕ) : (pathG 3 □ pathG n).ECCAt k := sorry

end GridGen.Four

/-! ### 18. Every grid at list sizes at least seven

Kirov–Naimi's Question 1 asks whether every grid is ECC at every list size. Proved in
`GridGen/Gauge/` for every rectangle at every `k ≥ 7`, uniformly in the height. Each column is
relabelled by a vertically consistent bijection onto `{0, …, k-1}`, which makes the telescoped
quantity a count of correspondence colourings. At each seam a deleted seam pair gains at least a
box-bounded fraction; each label transposition loses at most an explicit `ε_k`, by a Kempe-chain
swap and a crossing-path count. For every `k ≥ 8`, in addition:
* the next column's states are read as *relaxed* label states, and each relaxed diagonal pair
  gains at least a box-bounded fraction (`152/27675` at `k = 8`); a potential charges every
  transposition to a star or a vertical list difference;
* the transpositions run through labels left unmatched by the deleted pairs, so the two-cell
  crossing path has one phase;
* crossing paths are counted exactly up to eighteen cells (the counts do not depend on `k`).
The constants are sharper at `k = 8` and uniform in `k` for `k ≥ 9`.
At `k = 7`, in addition, each transposition is charged to the star deleted just before it: the
crossing paths with an end at the hole row, and the three-cell path through the star's own cell,
are bounded against the star's hit event; shortest crossing paths are chordless and are counted
to twenty cells; the growth of the hit event between a colour's two transpositions is bounded
inside the hit event.
-/

namespace ListColoring

open SimpleGraph
open scoped SimpleGraph

/-- Every rectangular grid, with both dimensions unrestricted, is ECC at list sizes ≥ 7. -/
theorem ecc_boxProd_pathG_of_seven {k : ℕ} (hk : 7 ≤ k) (r n : ℕ) :
    (pathG r □ pathG n).ECCAt k := sorry

end ListColoring

/-! ### 19. Height-five grids at list sizes at least five

Kirov–Naimi's Question 1 for the `5 × (n+1)` grids at every `k ≥ 5`, proved in `GridGen/Five/`:
the column-lookback route of §17 with five rows, a per-pattern invariant box of pattern weights,
an analytic certificate for all but 24 small list mismatches, and exact certificates for those
(`k = 6`); at `k = 5` a cone of five transient rays and a narrow invariant box instead of the box;
§18's `k ≥ 7` for the rest.
-/

namespace GridGen.Five

open SimpleGraph ListColoring
open scoped SimpleGraph

/-- Every `5 × (n+1)` grid is ECC at every list size at least five. -/
theorem ecc_boxProd_pathG_four {k : ℕ} (hk : 5 ≤ k) (n : ℕ) : (pathG 4 □ pathG n).ECCAt k := sorry

end GridGen.Five

/-! ### 20. Height-six grids at list sizes at least six

Kirov–Naimi's Question 1 for the `6 × (n+1)` grids at every `k ≥ 6`, proved in `GridGen/Six/`: the
column-lookback route with six rows, a cone of five transient rays and a narrow invariant box of
pattern weights, a chain-fibre pattern bound, and certificates over every list-mismatch class;
§18's `k ≥ 7` for the rest.
-/

namespace GridGen.Six

open SimpleGraph ListColoring
open scoped SimpleGraph

/-- Every `6 × (n+1)` grid is ECC at every list size at least six. -/
theorem ecc_boxProd_pathG_five {k : ℕ} (hk : 6 ≤ k) (n : ℕ) : (pathG 5 □ pathG n).ECCAt k := sorry

end GridGen.Six

/-! ### 21. A clique times a star: Question 1 is false

Kirov–Naimi §6 Question 1 asks whether the Cartesian product of two graphs that are
enumeratively chromatic-choosable at `n` is so too, for `n ≥ 3`.  It is not: `K_k □ K_{1,k!}` has a
`k`-list assignment with no colouring.  The construction is the standard example of a Cartesian
product that is not chromatic-choosable — Borowiecki, Jendrol', Král' and Miškuf, Discrete Math.
306 (2006); Kaul and Mudrock, arXiv:1811.02420 — and is not ours; formalized in
`ProductCounterexample/`.
-/

namespace ProductCounterexample

open SimpleGraph
open scoped SimpleGraph

/-- **Kirov–Naimi 2016, §6, Question 1**, verbatim: *is the product of two `n`-monophilic graphs
`n`-monophilic*, for `n ≥ 3`?  Stated as a proposition so that its refutation is a theorem. -/
def ProductQuestion : Prop :=
  ∀ (n : ℕ), 3 ≤ n →
    ∀ {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
      (G : SimpleGraph α) [DecidableRel G.Adj] (H : SimpleGraph β) [DecidableRel H.Adj],
      G.ECCAt n → H.ECCAt n → (G □ H).ECCAt n

/-- **The answer to Question 1: no.** -/
theorem not_productQuestion : ¬ ProductQuestion := sorry

end ProductCounterexample

/-! ### 22. Graphs built by pendant vertices and ears on edges (outerplanar graphs)

Not from the paper; see `provenance.md`.  Proved in `Outerplanar/`.
`EarBuilt G m₀ univ` says `G` is built from nothing by adding a vertex with at most one earlier
neighbour, or an ear of at least `max m₀ 1` new vertices on an existing edge.  For `m₀ = 1` every
block is an edge or an edge-retaining 2-sum of cycles; every outerplanar graph is such a graph.
Mathlib has no planarity, so that inclusion is formal only for polygon dissections (the
outerplanar graphs with a Hamiltonian cycle).  With three colours and arbitrary triangles, every
polygon dissection is `3`-ECC (`Outerplanar.Full.ecc_three_of_isDissection_full`).
-/

namespace Outerplanar

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The induced subgraph on `S` is built by pendant vertices and by ears of at least `m₀`
vertices on edges. -/
inductive EarBuilt (m₀ : ℕ) : Finset V → Prop
  | empty : EarBuilt m₀ ∅
  | pendant (S : Finset V) (x : V) (hx : x ∉ S) (hS : EarBuilt m₀ S)
      (hdeg : (S.filter (G.Adj x)).card ≤ 1) : EarBuilt m₀ (insert x S)
  | ear (S : Finset V) (m : ℕ) (hm : 1 ≤ m) (hm₀ : m₀ ≤ m) (u v : V) (hu : u ∈ S) (hv : v ∈ S)
      (huv : G.Adj u v) (x : Fin m → V) (hinj : Function.Injective x) (hxS : ∀ j, x j ∉ S)
      (hS : EarBuilt m₀ S)
      (hold : ∀ j, ∀ y ∈ S, G.Adj (x j) y ↔ (j.val = 0 ∧ y = u) ∨ (j.val + 1 = m ∧ y = v))
      (hnew : ∀ j j', G.Adj (x j) (x j') ↔ j.val + 1 = j'.val ∨ j'.val + 1 = j.val) :
      EarBuilt m₀ (S ∪ univ.image x)

/-- The induced subgraph on `S` is built from the one on `S₀` by pendant vertices and by ears
of at least `m₀` vertices on edges. -/
inductive EarBuiltFrom (m₀ : ℕ) (S₀ : Finset V) : Finset V → Prop
  | seed : EarBuiltFrom m₀ S₀ S₀
  | pendant (S : Finset V) (x : V) (hx : x ∉ S) (hS : EarBuiltFrom m₀ S₀ S)
      (hdeg : (S.filter (G.Adj x)).card ≤ 1) : EarBuiltFrom m₀ S₀ (insert x S)
  | ear (S : Finset V) (m : ℕ) (hm : 1 ≤ m) (hm₀ : m₀ ≤ m) (u v : V) (hu : u ∈ S) (hv : v ∈ S)
      (huv : G.Adj u v) (x : Fin m → V) (hinj : Function.Injective x) (hxS : ∀ j, x j ∉ S)
      (hS : EarBuiltFrom m₀ S₀ S)
      (hold : ∀ j, ∀ y ∈ S, G.Adj (x j) y ↔ (j.val = 0 ∧ y = u) ∨ (j.val + 1 = m ∧ y = v))
      (hnew : ∀ j j', G.Adj (x j) (x j') ↔ j.val + 1 = j'.val ∨ j'.val + 1 = j.val) :
      EarBuiltFrom m₀ S₀ (S ∪ univ.image x)

/-- The induced subgraph on `S` is a 2-tree: an edge, then vertices joined to exactly the two
ends of an existing edge. -/
inductive TwoTreeOn : Finset V → Prop
  | edge (u w : V) (h : G.Adj u w) : TwoTreeOn {u, w}
  | add (S : Finset V) (v u w : V) (hv : v ∉ S) (hu : u ∈ S) (hw : w ∈ S) (huw : G.Adj u w)
      (hS : TwoTreeOn S) (hnb : ∀ y ∈ S, G.Adj v y ↔ y = u ∨ y = w) : TwoTreeOn (insert v S)

/-- A *polygon dissection*: a graph on `Fin n` containing the Hamiltonian cycle
`0, 1, …, n - 1` and whose edges do not cross. These are the outerplanar graphs with a
Hamiltonian cycle, i.e. (for `n ≥ 3`) the 2-connected outerplanar graphs. -/
def IsDissection {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  (∀ i j : Fin n, i.val + 1 = j.val → G.Adj i j) ∧
  (∀ i j : Fin n, i.val = 0 → j.val + 1 = n → i ≠ j → G.Adj i j) ∧
  ∀ a b c d : Fin n, a < b → b < c → c < d → G.Adj a c → ¬ G.Adj b d

/-- **Graphs built by pendant vertices and ears on edges are `k`-ECC for `k ≥ 4`.**
In particular every outerplanar graph is. -/
theorem ecc_of_earBuilt_of_four_le {k : ℕ} (hk : 4 ≤ k) (h : EarBuilt G 1 univ) : G.ECCAt k :=
  sorry

/-- **If no ear closes a triangle, the graph is `3`-ECC.** -/
theorem ecc_three_of_earBuilt (h : EarBuilt G 2 univ) : G.ECCAt 3 := sorry

/-- **A 2-tree is allowed at three colours.** If `G` is built from a 2-tree on `S₀` by pendant
vertices and by ears of at least two vertices on edges, then `G` is `3`-ECC. -/
theorem ecc_three_of_twoTree_seed {S₀ : Finset V} (h₀ : TwoTreeOn G S₀)
    (h : EarBuiltFrom G 2 S₀ univ) : G.ECCAt 3 := sorry

/-- **Every outerplanar graph with a Hamiltonian cycle** (a polygon dissection) **is `k`-ECC
for `k ≥ 4`.** -/
theorem ecc_of_isDissection {n k : ℕ} (hk : 4 ≤ k) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (h : IsDissection G) : G.ECCAt k := sorry

/-- **A triangle-free polygon dissection is `3`-ECC.** -/
theorem ecc_three_of_isDissection {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (h : IsDissection G) (htri : ∀ a b c : Fin n, G.Adj a b → G.Adj b c → ¬ G.Adj a c) :
    G.ECCAt 3 := sorry

/-- **Every polygon dissection is `3`-ECC**, triangles included: `P(G, L) ≥ P(G, 3)` for every
assignment `L` of 3-element lists. -/
theorem Full.ecc_three_of_isDissection_full {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (h : IsDissection G) : G.ECCAt 3 := sorry

end Outerplanar

/-! #### Outerplanar graphs with cut vertices, at every `k ≥ 3`

A *block decomposition* (`BlockDecomp G ι`, verbatim from `Outerplanar/BlockModel.lean`): the
blocks are polygon dissections or single edges, embedded injectively, carrying all edges of `G`,
pairwise sharing at most one vertex, and arranged in a tree (deleting a block's edges disconnects
its vertices). Every outerplanar graph has one (its blocks); Mathlib has no planarity, so that
inclusion is not formalized. `k = 3` is the four-state automaton proof of `Outerplanar/Full/`;
`k ≥ 4` is the ear construction (`Outerplanar/FourBlocks.lean`, Claude, 2026-11-29). The
threshold `3` is best possible: two 4-cycles sharing a vertex are not 2-ECC (Kirov–Naimi,
Theorem 2).
-/

namespace Outerplanar

open Finset SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The edges of a block, as unordered pairs of vertices of `G`. -/
def blockEdgeSet {n : ℕ} (H : SimpleGraph (Fin n)) (ψ : Fin n → V) : Set (Sym2 V) :=
  {e | ∃ a b, H.Adj a b ∧ s(ψ a, ψ b) = e}

/-- **A decomposition of `G` into blocks that are polygon dissections** (or single edges),
arranged in a tree. -/
structure BlockDecomp (G : SimpleGraph V) (ι : Type) where
  /-- The number of vertices of each block. -/
  n : ι → ℕ
  /-- Each block, as a graph on its polygon `0, 1, …, n i - 1`. -/
  H : (i : ι) → SimpleGraph (Fin (n i))
  /-- The vertices of each block in `G`. -/
  ψ : (i : ι) → Fin (n i) → V
  two_le : ∀ i, 2 ≤ n i
  diss : ∀ i, IsDissection (H i)
  inj : ∀ i, Function.Injective (ψ i)
  /-- The edges of `G` are the edges of the blocks. -/
  adj : ∀ x y, G.Adj x y ↔ ∃ i a b, (H i).Adj a b ∧ ψ i a = x ∧ ψ i b = y
  /-- Two blocks share at most one vertex. -/
  meet : ∀ i j, i ≠ j → ∀ a b a' b', ψ i a = ψ j a' → ψ i b = ψ j b' → a = b
  /-- The blocks form a tree: without the edges of a block, its vertices are disconnected. -/
  tree : ∀ i (y y' : Fin (n i)), y ≠ y' →
    ¬ (G.deleteEdges (blockEdgeSet (H i) (ψ i))).Reachable (ψ i y) (ψ i y')

variable {G : SimpleGraph V} [DecidableRel G.Adj] {ι : Type}

/-- **Every outerplanar graph is `k`-ECC for every `k ≥ 3`**: every graph with a block
decomposition into polygon dissections satisfies `P(G, L) ≥ P(G, k)` for every assignment `L` of
`k`-element lists. -/
theorem ecc_of_blocks_of_three_le {k : ℕ} (hk : 3 ≤ k) (D : BlockDecomp G ι) : G.ECCAt k := sorry

end Outerplanar

/-! #### Graphs with no `K₂,₃` minor, at every `k ≥ 3`

Outerplanar graphs are exactly the graphs with no `K₄` and no `K₂,₃` minor (Chartrand–Harary 1967),
so the theorem below contains them. Proved in `Outerplanar/Minor/`. The threshold `3` is best possible (two 4-cycles sharing a vertex).
-/

namespace Outerplanar

open SimpleGraph

variable {V : Type}

/-- `H` is a minor of `G`: pairwise disjoint nonempty branch sets, each connected in `G` through
its own vertices, with a `G`-edge between the branch sets of adjacent vertices of `H`. -/
def IsMinor {W : Type} (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∃ B : W → Set V, (∀ w, (B w).Nonempty) ∧ (∀ w w', w ≠ w' → ∀ x ∈ B w, x ∉ B w') ∧
    (∀ w, ∀ x ∈ B w, ∀ y ∈ B w, ∃ p : G.Walk x y, ∀ z ∈ p.support, z ∈ B w) ∧
    ∀ w w', H.Adj w w' → ∃ x ∈ B w, ∃ y ∈ B w', G.Adj x y

variable [Fintype V] [DecidableEq V]

/-- **Every graph with no `K₂,₃` minor is `k`-ECC for every `k ≥ 3`**: `P(G, L) ≥ P(G, k)` for
every assignment `L` of `k`-element lists. In particular every outerplanar graph is. -/
theorem ecc_of_not_K23 (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 3 ≤ k)
    (h : ¬ IsMinor (completeBipartiteGraph (Fin 2) (Fin 3)) G) : G.ECCAt k := sorry

/-! ### 23. A minor-closed class has a uniform ECC threshold iff it excludes some `K₂,ₜ`

Proved in `Outerplanar/Wecc/Dichotomy/`. -/

/-- A class of graphs on small vertex types is closed under finite minors. -/
def FiniteMinorClosed (C : ∀ {V : Type}, SimpleGraph V → Prop) : Prop :=
  ∀ {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W},
    C G → IsMinor H G → C H

/-- One list size at which every finite member of a class is ECC. -/
def ClassECCAt (C : ∀ {V : Type}, SimpleGraph V → Prop) (k : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    C G → G.ECCAt k

/-- **The minor-closed ECC dichotomy.** A minor-closed class of finite graphs is `k`-ECC for all
large `k`, uniformly over the class, if and only if it excludes some `K₂,ₜ` as a minor. -/
theorem Wecc.Dichotomy.uniform_iff {C : ∀ {V : Type}, SimpleGraph V → Prop}
    (hc : FiniteMinorClosed C) : (∃ k₀, ∀ k ≥ k₀, ClassECCAt C k) ↔
      ∃ t : ℕ, ∀ {V : Type} [Fintype V] {G : SimpleGraph V}, C G →
        ¬ IsMinor (completeBipartiteGraph (Fin 2) (Fin t)) G := sorry

end Outerplanar
