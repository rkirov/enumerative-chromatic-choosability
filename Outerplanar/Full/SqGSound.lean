/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Full.SqGDefs

/-!
# Pinned Gibbs records for squares with loaded sides: soundness (milestone M6)

**`checkG_sound`**: a record that passes `checkG` (`Outerplanar/Full/SqGDefs.lean`) bounds the
output of every square on its pinned root matching. The square is given by three scaled tables
`H j` (side `j`, indices of its two lists), its output is `sqH H a b = ∑ s u, H₀ a s · H₁ s u ·
H₂ u b`; unloaded sides dominate their minimum `mm`, loaded sides have product at least `B j` on
the pinned child matching. Then

  `(Rn / Rd) · ∏_{loaded} B j · kc ≤ ∏_k sqH H (root cell k)`.

The proof is `gibbs_pow` (`Outerplanar/Full/Gibbs.lean`, from `kernel_bound`) with root cells
`ι = Fin 6`, loaded cells `κ = Cell × Cell × Cell`, the masses read off the entry list (`fl`,
`sum_fl`, `prod_fl`), and the loaded marginals turned into the products over the child matchings by
a fibrewise product (`fam_prod`): a marginal `∑_f μ_f · 1_{perms6 f}` gives `∏_f (∏_{perms6 f} H)^{μ_f}`.

The certificate format is agy's pure-integer Gibbs format (2026-11-28 interactive session,
`verify_exact_int_gibbs` of `cert_full_outerplanar_exact.py`), aggregated by cells. Formal
statements new to this project; formalized by Claude.
-/

namespace Outerplanar.Full

open Finset

/-! ### The entries as a function -/

/-- The mass of the entry list at a pair (root cell, loaded cells). -/
def fl (es : List (ℕ × ℕ)) (x : Fin 6 × Cells) : ℕ :=
  (es.map fun e => if decK e.1 = x then e.2 else 0).sum

theorem fl_cons (e : ℕ × ℕ) (es : List (ℕ × ℕ)) (x : Fin 6 × Cells) :
    fl (e :: es) x = (if decK e.1 = x then e.2 else 0) + fl es x := by
  simp [fl]

theorem sum_fl (es : List (ℕ × ℕ)) (P : Fin 6 × Cells → Prop) [DecidablePred P] :
    ∑ x, (if P x then fl es x else 0) = (es.map fun e => if P (decK e.1) then e.2 else 0).sum := by
  induction es with
  | nil => simp [fl]
  | cons e es ih =>
    have h : ∀ x, (if P x then fl (e :: es) x else 0)
        = (if decK e.1 = x then (if P x then e.2 else 0) else 0) + (if P x then fl es x else 0) := by
      intro x
      rw [fl_cons]
      by_cases h1 : P x <;> by_cases h2 : decK e.1 = x <;> simp [h1, h2]
    simp only [h, sum_add_distrib, sum_ite_eq, mem_univ, if_true, ih, List.map_cons, List.sum_cons]

theorem fl_eq_zero {es : List (ℕ × ℕ)} {x : Fin 6 × Cells} (h : x ∉ es.map fun e => decK e.1) :
    fl es x = 0 := by
  unfold fl
  refine List.sum_eq_zero fun n hn => ?_
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hn
  have : decK e.1 ≠ x := fun h' => h (List.mem_map.mpr ⟨e, he, h'⟩)
  simp [this]

theorem prod_fl {M : Type*} [CommMonoid M] (es : List (ℕ × ℕ))
    (hnd : (es.map fun e => decK e.1).Nodup) (Φ : Fin 6 × Cells → ℕ → M) (h0 : ∀ x, Φ x 0 = 1) :
    ∏ x, Φ x (fl es x) = (es.map fun e => Φ (decK e.1) e.2).prod := by
  induction es with
  | nil => simp [fl, h0]
  | cons e es ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨hn, hnd⟩ := hnd
    have hz := fl_eq_zero hn
    set k := decK e.1
    have e1 : ∏ x, Φ x (fl (e :: es) x) = Φ k e.2 * ∏ x ∈ univ.erase k, Φ x (fl es x) := by
      rw [← mul_prod_erase univ _ (mem_univ k), fl_cons, if_pos rfl, hz, add_zero]
      congr 1
      refine prod_congr rfl fun x hx => ?_
      rw [fl_cons, if_neg (Ne.symm (ne_of_mem_erase hx)), zero_add]
    have e2 : ∏ x, Φ x (fl es x) = ∏ x ∈ univ.erase k, Φ x (fl es x) := by
      rw [← mul_prod_erase univ _ (mem_univ k), hz, h0, one_mul]
    rw [e1, ← e2, ih hnd, List.map_cons, List.prod_cons]

/-! ### Keys -/

/-- The number of a cell. -/
def cellNum (c : Cell) : ℕ := 3 * c.1.val + c.2.val

/-- A key, encoded. -/
def encK (x : Fin 6 × Cells) : ℕ :=
  x.1.val + 6 * (cellNum x.2.1 + 9 * cellNum x.2.2.1 + 81 * cellNum x.2.2.2)

theorem encK_decK_all : ((List.range 4374).all fun k => encK (decK k) == k) = true := by
  decide +kernel

theorem encK_decK {k : ℕ} (hk : k < 4374) : encK (decK k) = k := by
  have := List.all_eq_true.mp encK_decK_all k (List.mem_range.mpr hk)
  simpa using this

theorem decK_inj {a b : ℕ} (ha : a < 4374) (hb : b < 4374) (h : decK a = decK b) : a = b := by
  rw [← encK_decK ha, ← encK_decK hb, h]

theorem keysOK_spec : ∀ {es : List (ℕ × ℕ)}, keysOK es = true →
    (∀ e ∈ es, e.1 < 4374) ∧ es.Pairwise (fun e f => e.1 < f.1)
  | [], _ => ⟨by simp, List.Pairwise.nil⟩
  | e :: rest, h => by
    simp only [keysOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨he, hhd⟩, hr⟩ := h
    obtain ⟨hlt, hpw⟩ := keysOK_spec hr
    refine ⟨fun f hf => ?_, List.Pairwise.cons ?_ hpw⟩
    · rcases List.mem_cons.mp hf with rfl | hf
      · exact he
      · exact hlt f hf
    · intro f hf
      cases rest with
      | nil => simp at hf
      | cons f₀ rest' =>
        simp only [decide_eq_true_eq] at hhd
        rcases List.mem_cons.mp hf with rfl | hf'
        · exact hhd
        · exact hhd.trans (List.rel_of_pairwise_cons hpw hf')

theorem keysOK_nodup {es : List (ℕ × ℕ)} (h : keysOK es = true) :
    (es.map fun e => decK e.1).Nodup := by
  obtain ⟨hlt, hpw⟩ := keysOK_spec h
  rw [List.Nodup, List.pairwise_map]
  refine List.Pairwise.imp_of_mem (fun {e f} he hf h1 heq => ?_) hpw
  exact absurd (decK_inj (hlt e he) (hlt f hf) heq) (Nat.ne_of_lt h1)

/-- Sums over pairs. -/
theorem sum_pair (φ : Fin 6 × Cells → ℕ) : ∑ x, φ x = ∑ i, ∑ y, φ (i, y) :=
  Fintype.sum_prod_type φ

theorem sum_row (φ : Fin 6 × Cells → ℕ) (i : Fin 6) :
    ∑ x, (if x.1 = i then φ x else 0) = ∑ y, φ (i, y) := by
  rw [sum_pair, Finset.sum_eq_single i]
  · simp
  · intro b _ hb; simp [hb]
  · simp

/-! ### The small checks -/

theorem allFin6_spec {p : Fin 6 → Bool} (h : allFin6 p = true) (i : Fin 6) : p i = true := by
  simp only [allFin6, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
  fin_cases i <;> assumption

theorem allFin3_spec {p : Fin 3 → Bool} (h : allFin3 p = true) (j : Fin 3) : p j = true := by
  simp only [allFin3, Bool.and_eq_true] at h
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  fin_cases j <;> assumption

theorem lsum_eq (es : List (ℕ × ℕ)) (p : Fin 6 × Cells → Bool) :
    lsum es p = ∑ x, (if p x = true then fl es x else 0) := by
  rw [sum_fl]; rfl

theorem famIdx_spec {σ : Fin 3 → Fin 3} {c : Cell} {k : Fin 6}
    (h : famIdx σ c = some k) : gp σ k = c := by
  unfold famIdx at h
  split_ifs at h with h0 h1 h2 h3 h4 h5 <;> (cases h; assumption)

theorem inFam_iff {σ : Fin 3 → Fin 3} {c : Cell} : inFam σ c = true ↔ ∃ k, gp σ k = c := by
  constructor
  · intro h
    unfold inFam at h
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp h
    exact ⟨k, famIdx_spec hk⟩
  · rintro ⟨k, rfl⟩
    unfold inFam famIdx
    split_ifs with h0 h1 h2 h3 h4 h5 <;> first | rfl | (fin_cases k <;> simp_all)

theorem gp_perms6_inj : ∀ f : Fin 6, Function.Injective (gp (perms6 f)) := by decide

/-- **The product over the cells of a matching.** -/
theorem fam_prod (f : Fin 6) (X : Cell → ℝ) :
    ∏ c : Cell, (if inFam (perms6 f) c = true then X c else 1) = ∏ k, X (gp (perms6 f) k) := by
  rw [← prod_filter]
  have e : univ.filter (fun c : Cell => inFam (perms6 f) c = true) = univ.image (gp (perms6 f)) := by
    ext c
    simp only [mem_filter, mem_univ, true_and, mem_image, inFam_iff]
  rw [e, prod_image fun k _ k' _ h => gp_perms6_inj f h]

theorem tgt_eq (g : GRec) (j : Fin 3) (c : Cell) :
    tgt g j c = ∑ f : Fin 6, g.mu j f * (if inFam (perms6 f) c = true then 1 else 0) := by
  simp only [tgt, b2n, Fin.sum_univ_six]

theorem musum_eq (g : GRec) (j : Fin 3) : musum g j = ∑ f : Fin 6, g.mu j f := by
  simp only [musum, Fin.sum_univ_six]

theorem allCell_spec {p : Cell → Bool} (h : allCell p = true) (c : Cell) : p c = true := by
  simp only [allCell, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h00, h01⟩, h02⟩, h10⟩, h11⟩, h12⟩, h20⟩, h21⟩, h22⟩ := h
  obtain ⟨a, b⟩ := c
  fin_cases a <;> fin_cases b <;> assumption

/-! ### Soundness -/

/-- The output of a square on its (scaled) tables. -/
noncomputable def sqH (H : Fin 3 → Fin 3 → Fin 3 → ℝ) (a b : Fin 3) : ℝ :=
  ∑ s, ∑ u, H 0 a s * H 1 s u * H 2 u b

/-- The loaded factor of side `j` at the cell `c`. -/
noncomputable def wj (g : GRec) (H : Fin 3 → Fin 3 → Fin 3 → ℝ) (j : Fin 3) (c : Cell) : ℝ :=
  if g.ld j = true then H j c.1 c.2 else 1

section sound

variable {g : GRec} {H : Fin 3 → Fin 3 → Fin 3 → ℝ}

theorem edge_factor
    (hunl : ∀ j, g.ld j = false → ∀ s u, (mm (g.md j) (g.cd j) s u : ℝ) ≤ H j s u)
    (j : Fin 3) (c : Cell) : (ewt g c j : ℝ) * wj g H j (lcell g c j) ≤ H j c.1 c.2 := by
  unfold ewt wj lcell
  by_cases hl : g.ld j = true
  · simp [hl]
  · simp only [hl, Bool.false_eq_true, if_false, mul_one]
    exact hunl j (by simpa using hl) c.1 c.2

theorem wj_nonneg (hH0 : ∀ j s u, 0 ≤ H j s u) (j : Fin 3) (c : Cell) : 0 ≤ wj g H j c := by
  unfold wj; split_ifs; exacts [hH0 _ _ _, zero_le_one]

theorem pathAB_cast (a b : Fin 3) (y : Cells) :
    (pathAB g a b y : ℝ) = ∑ s, ∑ u, (pterm g a b y s u : ℝ) := by
  simp only [pathAB, Fin.sum_univ_three]; push_cast; ring

/-- **One path.** -/
theorem path_le (hH0 : ∀ j s u, 0 ≤ H j s u)
    (hunl : ∀ j, g.ld j = false → ∀ s u, (mm (g.md j) (g.cd j) s u : ℝ) ≤ H j s u)
    (a s u b : Fin 3) :
    ∑ y : Cells, (pterm g a b y s u : ℝ) * ∏ j, wj g H j (ycomp y j)
      ≤ H 0 a s * H 1 s u * H 2 u b := by
  unfold pterm
  have e : ∀ y : Cells, ((if yOf g a s u b = y then wtOf g a s u b else 0 : ℕ) : ℝ)
      * ∏ j, wj g H j (ycomp y j)
      = if yOf g a s u b = y then (wtOf g a s u b : ℝ) * ∏ j, wj g H j (ycomp y j) else 0 := by
    intro y
    by_cases h : yOf g a s u b = y <;> simp [h]
  simp only [e, sum_ite_eq, mem_univ, if_true]
  have f0 := edge_factor hunl 0 (a, s)
  have f1 := edge_factor hunl 1 (s, u)
  have f2 := edge_factor hunl 2 (u, b)
  have n0 : (0 : ℝ) ≤ (ewt g (a, s) 0 : ℝ) * wj g H 0 (lcell g (a, s) 0) :=
    mul_nonneg (Nat.cast_nonneg _) (wj_nonneg hH0 _ _)
  have n1 : (0 : ℝ) ≤ (ewt g (s, u) 1 : ℝ) * wj g H 1 (lcell g (s, u) 1) :=
    mul_nonneg (Nat.cast_nonneg _) (wj_nonneg hH0 _ _)
  have n2 : (0 : ℝ) ≤ (ewt g (u, b) 2 : ℝ) * wj g H 2 (lcell g (u, b) 2) :=
    mul_nonneg (Nat.cast_nonneg _) (wj_nonneg hH0 _ _)
  have c0 : ycomp (yOf g a s u b) 0 = lcell g (a, s) 0 := rfl
  have c1 : ycomp (yOf g a s u b) 1 = lcell g (s, u) 1 := rfl
  have c2 : ycomp (yOf g a s u b) 2 = lcell g (u, b) 2 := rfl
  calc (wtOf g a s u b : ℝ) * ∏ j, wj g H j (ycomp (yOf g a s u b) j)
      = ((ewt g (a, s) 0 : ℝ) * wj g H 0 (lcell g (a, s) 0))
          * ((ewt g (s, u) 1 : ℝ) * wj g H 1 (lcell g (s, u) 1))
          * ((ewt g (u, b) 2 : ℝ) * wj g H 2 (lcell g (u, b) 2)) := by
        rw [Fin.prod_univ_three, c0, c1, c2]; simp only [wtOf, Nat.cast_mul]; ring
    _ ≤ H 0 a s * H 1 s u * H 2 u b :=
        mul_le_mul (mul_le_mul f0 f1 n1 (n0.trans f0)) f2 n2
          (mul_nonneg (n0.trans f0) (n1.trans f1))

/-- **The paths through a root cell.** -/
theorem pathT_le (hH0 : ∀ j s u, 0 ≤ H j s u)
    (hunl : ∀ j, g.ld j = false → ∀ s u, (mm (g.md j) (g.cd j) s u : ℝ) ≤ H j s u) (a b : Fin 3) :
    ∑ y : Cells, (pathAB g a b y : ℝ) * ∏ j, wj g H j (ycomp y j) ≤ sqH H a b := by
  simp only [pathAB_cast, sum_mul]
  rw [sum_comm]
  unfold sqH
  refine sum_le_sum fun s _ => ?_
  rw [sum_comm]
  exact sum_le_sum fun u _ => path_le hH0 hunl a s u b

theorem fiber_prod (G : Cell → ℝ) (c : Cells → ℕ) (j : Fin 3) :
    ∏ y : Cells, G (ycomp y j) ^ c y
      = ∏ z : Cell, G z ^ (∑ y, if ycomp y j = z then c y else 0) := by
  rw [← Finset.prod_fiberwise univ (fun y => ycomp y j)]
  refine prod_congr rfl fun z _ => ?_
  rw [← sum_filter, ← prod_pow_eq_pow_sum]
  exact prod_congr rfl fun y hy => by rw [(mem_filter.mp hy).2]

/-- **A loaded side**: a cell marginal `∑_f μ_f · 1_{perms6 f}` gives the product of the child
six-family products. -/
theorem loaded_prod (B : ℝ) (hB : 0 ≤ B) (j : Fin 3) (hj : g.ld j = true)
    (hld : ∀ f, g.mu j f ≠ 0 → B ≤ ∏ k, H j (gp (perms6 f) k).1 (gp (perms6 f) k).2) :
    B ^ musum g j ≤ ∏ z : Cell, wj g H j z ^ tgt g j z := by
  have e1 : ∀ z : Cell, wj g H j z ^ tgt g j z
      = ∏ f : Fin 6, (if inFam (perms6 f) z = true then H j z.1 z.2 else 1) ^ g.mu j f := by
    intro z
    rw [tgt_eq, ← prod_pow_eq_pow_sum]
    refine prod_congr rfl fun f _ => ?_
    simp only [wj, hj, if_true]
    split_ifs <;> simp [pow_mul, mul_comm]
  simp only [e1]
  rw [prod_comm, musum_eq, ← prod_pow_eq_pow_sum]
  refine prod_le_prod₀ (fun f _ => pow_nonneg hB _) fun f _ => ?_
  rw [prod_pow, fam_prod f (fun c => H j c.1 c.2)]
  by_cases hf : g.mu j f = 0
  · simp [hf]
  · exact pow_le_pow_left₀ hB (hld f hf) _

/-- **Soundness of a record.** -/
theorem checkG_sound (h : checkG g = true) (B : Fin 3 → ℝ) (hH0 : ∀ j s u, 0 ≤ H j s u)
    (hB : ∀ j, 0 ≤ B j)
    (hunl : ∀ j, g.ld j = false → ∀ s u, (mm (g.md j) (g.cd j) s u : ℝ) ≤ H j s u)
    (hld : ∀ j, g.ld j = true → ∀ f, g.mu j f ≠ 0 →
      B j ≤ ∏ k, H j (gp (perms6 f) k).1 (gp (perms6 f) k).2) :
    (g.Rn : ℝ) / g.Rd * (∏ j, if g.ld j = true then B j else 1) * (kc g : ℝ) ≤
      ∏ k, sqH H (gp (perms6 g.s0) k).1 (gp (perms6 g.s0) k).2 := by
  set es := unpack g.cnt g.pk with hes
  have h' : checkE g es = true := h
  simp only [checkE, Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq] at h'
  obtain ⟨⟨⟨⟨⟨hr, hRd⟩, hk⟩, hrow⟩, hmarg⟩, hbig⟩ := h'
  have hnd := keysOK_nodup hk
  set B' : ℝ := ∏ j, if g.ld j = true then B j else 1 with hB'
  have hB'0 : 0 ≤ B' := prod_nonneg fun j _ => by split_ifs; exacts [hB j, zero_le_one]
  set f : Fin 6 → Cells → ℕ := fun i y => fl es (i, y) with hf
  set w : Cells → ℝ := fun y => ∏ j, wj g H j (ycomp y j) with hw
  have hw0 : ∀ y, 0 ≤ w y := fun y => prod_nonneg fun j _ => wj_nonneg hH0 _ _
  -- the rows
  have hrowF : ∀ i, ∑ y, f i y = g.r := by
    intro i
    have := beq_iff_eq.mp (allFin6_spec hrow i)
    rw [lsum_eq] at this
    simp only [decide_eq_true_eq] at this
    rw [sum_row] at this
    exact this
  -- the loaded marginals
  have hcol : ∀ j, g.ld j = true → musum g j = g.r ∧ ∀ z,
      (∑ y : Cells, if ycomp y j = z then ∑ i, f i y else 0) = tgt g j z := by
    intro j hj
    have hm := allFin3_spec hmarg j
    rw [hj, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hm
    refine ⟨hm.1, fun z => ?_⟩
    have := beq_iff_eq.mp (allCell_spec hm.2 z)
    rw [lsum_eq, sum_pair, sum_comm] at this
    rw [← this]
    refine sum_congr rfl fun y _ => ?_
    simp only [decide_eq_true_eq]
    split_ifs <;> simp [hf]
  -- the loaded product
  have hP : B' ^ g.r ≤ ∏ y, w y ^ (∑ i, f i y) := by
    have e1 : ∏ y, w y ^ (∑ i, f i y)
        = ∏ j, ∏ y : Cells, wj g H j (ycomp y j) ^ (∑ i, f i y) := by
      simp only [hw, ← prod_pow]; rw [prod_comm]
    rw [e1, hB', ← prod_pow]
    refine prod_le_prod₀ (fun j _ => by
      split_ifs; exacts [pow_nonneg (hB j) _, by simp]) fun j _ => ?_
    rw [fiber_prod (wj g H j) (fun y => ∑ i, f i y) j]
    by_cases hj : g.ld j = true
    · rw [if_pos hj]
      obtain ⟨hmu, hz⟩ := hcol j hj
      simp only [hz]
      rw [← hmu]
      exact loaded_prod (B j) (hB j) j hj (hld j hj)
    · rw [if_neg hj]
      simp [wj, hj]
  -- the products of the entries
  have hNn : ∏ i, ∏ y, ((f i y : ℕ) : ℝ) ^ f i y = (prodNn es : ℝ) := by
    rw [← Fintype.prod_prod_type' (fun i y => ((fl es (i, y) : ℕ) : ℝ) ^ fl es (i, y))]
    rw [prod_fl es hnd (fun _ m => ((m : ℕ) : ℝ) ^ m) (fun _ => by simp)]
    simp [prodNn, Nat.cast_list_prod, List.map_map, Function.comp_def]
  have hTn : ∏ i, ∏ y, ((pathT g i y : ℕ) : ℝ) ^ f i y = (prodTn g es : ℝ) := by
    rw [← Fintype.prod_prod_type' (fun i y => ((pathT g i y : ℕ) : ℝ) ^ fl es (i, y))]
    rw [prod_fl es hnd (fun x m => ((pathT g x.1 x.2 : ℕ) : ℝ) ^ m) (fun _ => by simp)]
    simp [prodTn, Nat.cast_list_prod, List.map_map, Function.comp_def]
  -- the numbers
  set X : ℝ := (g.Rn : ℝ) / g.Rd * B' * (kc g : ℝ) with hX
  have hX0 : 0 ≤ X := by positivity
  have hRdp : (0 : ℝ) < g.Rd := by exact_mod_cast hRd
  have hbig' : ((g.Rn : ℝ) ^ g.r * (kc g : ℝ) ^ g.r * prodNn es)
      ≤ (g.Rd : ℝ) ^ g.r * (g.r : ℝ) ^ (6 * g.r) * prodTn g es := by exact_mod_cast hbig
  have hnum : (∏ i, ∏ y, ((f i y : ℕ) : ℝ) ^ f i y) * X ^ g.r
      ≤ (g.r : ℝ) ^ (g.r * Fintype.card (Fin 6)) * (∏ i, ∏ y, ((pathT g i y : ℕ) : ℝ) ^ f i y)
        * B' ^ g.r := by
    rw [hNn, hTn, Fintype.card_fin]
    have hD : (0 : ℝ) < (g.Rd : ℝ) ^ g.r := pow_pos hRdp _
    have hq : (0 : ℝ) ≤ B' ^ g.r / (g.Rd : ℝ) ^ g.r := by positivity
    calc (prodNn es : ℝ) * X ^ g.r
        = ((g.Rn : ℝ) ^ g.r * (kc g : ℝ) ^ g.r * prodNn es) * (B' ^ g.r / (g.Rd : ℝ) ^ g.r) := by
          rw [hX, mul_pow, mul_pow, div_pow]; field_simp
      _ ≤ ((g.Rd : ℝ) ^ g.r * (g.r : ℝ) ^ (6 * g.r) * prodTn g es)
            * (B' ^ g.r / (g.Rd : ℝ) ^ g.r) := mul_le_mul_of_nonneg_right hbig' hq
      _ = _ := by rw [mul_comm g.r 6]; field_simp
  have key := gibbs_pow (fun i => sqH H (gp (perms6 g.s0) i).1 (gp (perms6 g.s0) i).2) w hw0
    (pathT g) f (fun i => pathT_le hH0 hunl _ _) g.r hrowF (B' ^ g.r) (X ^ g.r) hP hnum
  have hF0 : 0 ≤ ∏ k, sqH H (gp (perms6 g.s0) k).1 (gp (perms6 g.s0) k).2 :=
    prod_nonneg fun k _ => sum_nonneg fun s _ => sum_nonneg fun u _ =>
      mul_nonneg (mul_nonneg (hH0 _ _ _) (hH0 _ _ _)) (hH0 _ _ _)
  exact (pow_le_pow_iff_left₀ hX0 hF0 (Nat.pos_iff_ne_zero.mp hr)).mp key

end sound

end Outerplanar.Full
