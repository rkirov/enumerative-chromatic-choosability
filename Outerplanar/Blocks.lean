/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Full
import Outerplanar.FourBlocks

/-!
# Outerplanar graphs are `k`-ECC for every `k ≥ 3`

**`ecc_of_blocks_of_three_le`**: a graph with a block decomposition into polygon dissections
(`BlockDecomp`, `Outerplanar/BlockModel.lean`; every outerplanar graph, given by its blocks) is
`k`-ECC for every `k ≥ 3`: `P(G, L) ≥ P(G, k)` for every assignment `L` of `k`-element lists.

* `k = 3` is `Outerplanar.Full.ecc_three_of_blocks_full` (`Outerplanar/Full/`);
* `k ≥ 4` is `ecc_of_blocks_of_four_le` (`Outerplanar/FourBlocks.lean`).

The threshold `3` is best possible: two 4-cycles sharing a vertex form an outerplanar graph that
is not 2-ECC (Kirov–Naimi 2016, Theorem 2: it is bipartite and its core is not a cycle).

The index type of the blocks is finite automatically (`BlockDecomp.finite`): distinct blocks have
distinct edges `ψ i 0 ψ i 1`. Formalized by Claude.
-/

namespace Outerplanar

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ι : Type}

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- A block decomposition has finitely many blocks: `i ↦ s(ψ i 0, ψ i 1)` is injective, since
two blocks share at most one vertex. -/
theorem BlockDecomp.finite (D : BlockDecomp G ι) : Finite ι := by
  let e : ι → Sym2 V := fun i =>
    s(D.ψ i ⟨0, by have := D.two_le i; omega⟩, D.ψ i ⟨1, by have := D.two_le i; omega⟩)
  refine Finite.of_injective e fun i j hij => ?_
  by_contra hne
  rcases Sym2.eq_iff.mp hij with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · have := D.meet i j hne _ _ _ _ h0 h1
    simp [Fin.ext_iff] at this
  · have := D.meet i j hne _ _ _ _ h0 h1
    simp [Fin.ext_iff] at this

/-- **Every graph with a block decomposition into polygon dissections is `k`-ECC for every
`k ≥ 3`**; in particular every outerplanar graph, given by its blocks. -/
theorem ecc_of_blocks_of_three_le {k : ℕ} (hk : 3 ≤ k) (D : BlockDecomp G ι) : G.ECCAt k := by
  rcases Nat.lt_or_ge k 4 with h | h
  · obtain rfl : k = 3 := by omega
    have := D.finite
    have := Fintype.ofFinite ι
    classical
    exact Full.ecc_three_of_blocks_full D
  · exact ecc_of_blocks_of_four_le h D

/-- **Every polygon dissection is `k`-ECC for every `k ≥ 3`** (an outerplanar graph with a
Hamiltonian cycle). -/
theorem ecc_of_isDissection_of_three_le {n k : ℕ} (hk : 3 ≤ k) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (h : IsDissection G) : G.ECCAt k := by
  rcases Nat.lt_or_ge k 4 with h' | h'
  · obtain rfl : k = 3 := by omega
    exact Full.ecc_three_of_isDissection_full G h
  · exact ecc_of_isDissection h' G h

end Outerplanar
