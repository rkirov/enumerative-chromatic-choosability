/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Full.Vertex
import Outerplanar.BlockFaces

/-!
# From the face closure of the automaton to 3-ECC

The graph-level part of the full outerplanar 3-ECC proof (agy, 2026-11-28 interactive session;
`ai_research_notes/OUTERPLANAR_FULL_3ECC_2026-11-28.md`, Theorem 2(3) and component C7). Every
edge carries the single demand `auto` (the union class `D1 ∪ DX ∪ W ∪ S(3)`), so the face rule,
the vertex rule and the glue of the generic block induction (`Outerplanar/BranchBuild.lean`,
`Outerplanar/TagBuiltW.lean`) are all constant, and the only mathematics left is the face closure:

* `AutoClosed hW` — every face (with `m ≥ 1` interior vertices) whose path edges are in the union
  class gives the union class on its root edge (components C1–C6, C8, C9 of the note);
* **`ecc_three_of_blocks_auto`** — if the face closure holds, every graph with a block
  decomposition (`Outerplanar/BlockModel.lean`: blocks are polygon dissections or single edges,
  arranged in a tree) is 3-ECC. Cut vertices are handled by `autoSys_vertexSound` (C7), the root
  by `autoSys_glue`.

The automaton proof is agy's; the formal statements are new to this project; formalized by
Claude.
-/

namespace Outerplanar.Full

open Finset BlockDecomp

variable {Wk : Finset ℕ → Finset ℕ → (ℕ → ℕ → ℝ) → ℝ → Prop}

/-- The face rule: every face is a closure step of the automaton. -/
def autoRule (t : ATag) (m : ℕ) (τ : Fin (m + 1) → ATag) : Prop :=
  t = .auto ∧ 1 ≤ m ∧ ∀ j, τ j = .auto

/-- The vertex rule: a branch is absorbed into an `auto` edge. -/
def autoVRule (t t₀ t₁ : ATag) : Prop := t = .auto ∧ t₀ = .auto ∧ t₁ = .auto

/-- **The face closure of the automaton**: a face whose path edges are in the union class gives
the union class on its root edge. -/
def AutoClosed (hW : WeakSpec Wk) : Prop :=
  ∀ m, 1 ≤ m → (autoSys hW).RuleSound ATag.auto m fun _ => ATag.auto

theorem autoRule_sound {hW : WeakSpec Wk} (hcl : AutoClosed hW) {t : ATag} {m : ℕ}
    {τ : Fin (m + 1) → ATag} (hr : autoRule t m τ) : (autoSys hW).RuleSound t m τ := by
  obtain ⟨rfl, hm, hτ⟩ := hr
  have : τ = fun _ => ATag.auto := funext hτ
  subst this
  exact hcl m hm

theorem autoVRule_sound {hW : WeakSpec Wk} {t t₀ t₁ : ATag} (hr : autoVRule t t₀ t₁) :
    (autoSys hW).VertexSound t t₀ t₁ := by
  obtain ⟨rfl, rfl, rfl⟩ := hr
  exact autoSys_vertexSound hW

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableRel G.Adj] [Fintype ι] [DecidableEq ι] in
theorem ruleOn_auto (hW : WeakSpec Wk) (D : BlockDecomp G ι) (U : Finset V) :
    RuleOn (R := autoSys hW) D autoRule (fun _ => ATag.auto) U :=
  fun _ _ _ _ _ _ _ _ he _ => ⟨rfl, he.one_le, fun _ => rfl⟩

omit [DecidableRel G.Adj] [Fintype ι] [DecidableEq ι] in
theorem splitOK_auto (hW : WeakSpec Wk) (D : BlockDecomp G ι) :
    SplitOK (R := autoSys hW) D autoVRule (fun _ => ATag.auto) :=
  fun _ _ _ _ _ => ⟨rfl, rfl, rfl⟩

/-- **Graphs with a block decomposition are 3-ECC, given the face closure of the automaton.** -/
theorem ecc_three_of_blocks_auto (hW : WeakSpec Wk) (hcl : AutoClosed hW)
    (D : BlockDecomp G ι) : G.ECCAt 3 := by
  classical
  -- every union of components is built
  have key : ∀ (n : ℕ) (s : Finset V), s.card ≤ n → (∀ v ∈ s, ∀ w, G.Reachable v w → w ∈ s) →
      ∃ tg, TagBuiltW G (autoSys hW) autoRule (fun _ _ => True) autoVRule s tg := by
    intro n
    induction n with
    | zero =>
      intro s hs _
      have : s = ∅ := card_eq_zero.mp (by omega)
      subst this
      exact ⟨_, TagBuiltW.empty (fun _ _ => ATag.plain)⟩
    | succ n ih =>
      intro s hs hcl'
      rcases s.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
      · exact ⟨_, TagBuiltW.empty (fun _ _ => ATag.plain)⟩
      set K := compR G v₀ with hK
      have hKs : K ⊆ s := fun w hw => hcl' v₀ hv₀ w (mem_compR.mp hw)
      have hv₀K : v₀ ∈ K := mem_compR.mpr (SimpleGraph.Reachable.refl _)
      have hcl'' : ∀ v ∈ s \ K, ∀ w, G.Reachable v w → w ∈ s \ K := by
        intro v hv w hw
        obtain ⟨hvs, hvK⟩ := mem_sdiff.mp hv
        refine mem_sdiff.mpr ⟨hcl' v hvs w hw, fun hwK => hvK ?_⟩
        exact mem_compR.mpr ((mem_compR.mp hwK).trans hw.symm)
      have hcard : (s \ K).card ≤ n := by
        have := card_lt_card ((ssubset_iff_of_subset (sdiff_subset (s := s) (t := K))).mpr
          ⟨v₀, hv₀, fun h => (mem_sdiff.mp h).2 hv₀K⟩)
        omega
      obtain ⟨tg', hT'⟩ := ih (s \ K) hcard hcl''
      have hset : s \ K ∪ K = s := sdiff_union_of_subset hKs
      by_cases hblk : ∃ (i : ι) (y : Fin (D.n i)), G.Reachable v₀ (D.ψ i y)
      · obtain ⟨i, y₀, h₀⟩ := hblk
        have hn := D.two_le i
        have h01 : (D.H i).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := (D.diss i).1 _ _ rfl
        have hr : G.Reachable v₀ (D.ψ i ⟨0, by omega⟩) :=
          h₀.trans (BlockDecomp.block_reachable (D := D) _ _)
        obtain ⟨tg, h⟩ := buildComp (D := D) (R := autoSys hW) (rule := autoRule)
          (glue := fun _ _ => True) (vrule := autoVRule) (tagR := fun _ => ATag.auto)
          (splitOK_auto hW D) i _ _ h01 trivial (ruleOn_auto hW D _) (ruleOn_auto hW D _)
          (s \ K) tg' hT' (fun v hv hrv => (mem_sdiff.mp hv).2
            (mem_compR.mpr (hr.trans hrv)))
        rw [halves_union h01.ne, compR_eq hr, ← hK, hset] at h
        exact ⟨tg, h⟩
      · -- an isolated vertex
        push Not at hblk
        have hiso : ∀ w, ¬ G.Adj v₀ w := fun w h => by
          obtain ⟨i, a, b, -, ha, -⟩ := (D.adj v₀ w).mp h
          exact hblk i a (by rw [ha])
        have hK1 : K = {v₀} := by
          ext w
          rw [mem_singleton, mem_compR]
          refine ⟨fun h => ?_, fun h => h ▸ SimpleGraph.Reachable.refl _⟩
          exact reach_closed (G' := G) (s := v₀) (P := fun w => w = v₀) rfl
            (fun u w _ huw hu => absurd (hu ▸ huw) (hiso w)) h
        have := TagBuiltW.iso (s \ K) tg' v₀ (fun h => (mem_sdiff.mp h).2 hv₀K)
          (fun z _ => hiso z) hT'
        have hs' : insert v₀ (s \ K) = s := by rw [insert_eq, union_comm, ← hK1, hset]
        rw [hs'] at this
        exact ⟨tg', this⟩
  obtain ⟨tg, h⟩ := key _ univ le_rfl fun _ _ _ _ => mem_univ _
  exact ecc_three_of_tagBuiltW G (fun _ _ _ hr => autoRule_sound hcl hr)
    (fun t₁ t₂ _ => autoSys_glue hW t₁ t₂) (fun _ _ _ hr => autoVRule_sound hr)
    (autoSys_transposable hW) h

end Outerplanar.Full
