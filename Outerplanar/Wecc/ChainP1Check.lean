/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.ChainP1Count
import Outerplanar.Wecc.ChainP1Log

/-!
# Theorem CH₁ for small `k`: the certificate checker

A computable test `CertOK` of a role table `(E, N)` (the roles present and their numbers of
colours) with integer role weights `ω`, a root role `ρ₀` and via classes. All quantities are
natural numbers or integers in the fixed point `2⁶⁴` of `ChainP1Log`, with `R = Rn / Rd`:
`massN` is `Rd` times the class mass, `WZ` the class weight, `XB` a bound of `Rd 2⁶⁴` times the
column defect, `pen` the flow penalty and `A₁ − A₂` the dual value. `ChainP1Sound` shows that
`CertOK` gives the hypotheses of `core_of_flow`.

## Provenance

A device of this formalization of Lemma D (`ai_research_notes/k24free/FABLE_CHAINS.md`, §2.2;
refereed CORRECT in `ai_research_notes/k24free/REFEREE_CHAINS.md`).

Formalized by Claude.
-/

namespace Outerplanar.Wecc

open Finset

/-- `0/1` of a Boolean, in `ℕ`. -/
def b2n (b : Bool) : ℕ := if b then 1 else 0

/-- The family of classes of a set of roles. -/
def inFamE (E : Finset Role) : Cls → Bool
  | .oo => true
  | .sing r => decide (r ∈ E)
  | .pair r₁ r₂ => decide (r₁ ∈ E) && decide (r₂ ∈ E)

section
variable (E : Finset Role) (N : Role → ℕ)

/-- The sum over the classes. -/
def cSum {M : Type*} [AddCommMonoid M] (g : Cls → M) : M :=
  g .oo + ∑ r ∈ E, (g (.sing r) + ∑ r₂ ∈ E, g (.pair r r₂))

/-- A property of every class. -/
def cAll (p : Cls → Prop) : Prop :=
  p .oo ∧ ∀ r ∈ E, p (.sing r) ∧ ∀ r₂ ∈ E, p (.pair r r₂)

instance (p : Cls → Prop) [DecidablePred p] : Decidable (cAll E p) := by
  unfold cAll; infer_instance

/-- The colours of `L` in `S`, in `T`, and the first colours with `a = 1`. -/
def nS : ℕ := ∑ ρ ∈ E, N ρ * b2n (rInS ρ)
def nT : ℕ := ∑ ρ ∈ E, N ρ * b2n (rInT ρ)
def nF : ℕ := ∑ ρ ∈ E, N ρ * b2n (rFirstIn ρ)

variable (k Rn Rd : ℕ)

/-- `Rd` times the class mass. -/
def massN : Cls → ℕ
  | .oo => (k - nS E N) * (k - nT E N) * Rd + (Rn - Rd) * (k - nS E N - nF E N)
  | .sing r => N r * ((k - nS E N) * Rd * b2n (rInT r) + (k - nT E N) * Rd * b2n (rInS r) +
      Rd * b2n (rInS r && rInT r) + (Rn - Rd) * (b2n (rFirstIn r) + b2n (rInS r && !rHasNext r)))
  | .pair r₁ r₂ => (if r₁ = r₂ then b2n (rInS r₁ && rInT r₂) * (N r₁ * N r₁ - N r₁) * Rd
      else b2n (rInS r₁ && rInT r₂) * N r₁ * N r₂ * Rd) +
      (Rn - Rd) * (if r₂ = rNext r₁ then b2n (rHasNext r₁) * N r₁ else 0)

variable (ω : Role → ℕ)

/-- The class weight. -/
def WZ (κ : Cls) : ℤ := ∑ ρ ∈ E, ((N ρ : ℤ) - κ.mult ρ) * ω ρ

/-- The class weight, as a natural number. -/
def WN (κ : Cls) : ℕ := (WZ E N ω κ).toNat

/-- `Rd 2⁶⁴ M / W`, rounded down and up. -/
def qL (κ : Cls) : ℕ := massN E N k Rn Rd κ * FX / WN E N ω κ
def qU (κ : Cls) : ℕ := cdiv (massN E N k Rn Rd κ * FX) (WN E N ω κ)

def GLo : ℕ := cSum E (qL E N k Rn Rd ω)
def GUp : ℕ := cSum E (qU E N k Rn Rd ω)
def HLo (ρ : Role) : ℕ :=
  cSum E (fun κ => if κ.mult ρ = 0 then 0 else κ.mult ρ * qL E N k Rn Rd ω κ)
def HUp (ρ : Role) : ℕ :=
  cSum E (fun κ => if κ.mult ρ = 0 then 0 else κ.mult ρ * qU E N k Rn Rd ω κ)

/-- `Rd (R + k − 1)`. -/
def Tn : ℕ := Rn + (k - 1) * Rd

/-- A bound of `Rd 2⁶⁴ |D_ρ|`. -/
def XB (ρ : Role) : ℕ :=
  max (((N ρ * Tn k Rn Rd * FX : ℕ) : ℤ) -
      ω ρ * ((N ρ : ℤ) * GUp E N k Rn Rd ω - HLo E N k Rn Rd ω ρ)).natAbs
    (((N ρ * Tn k Rn Rd * FX : ℕ) : ℤ) -
      ω ρ * ((N ρ : ℤ) * GLo E N k Rn Rd ω - HUp E N k Rn Rd ω ρ)).natAbs

variable (ρ₀ : Role) (via : Role → Cls)

/-- The defect bounds routed through the via class of `ρ'`. -/
def XBv (ρ' : Role) : ℕ :=
  ∑ ρ'' ∈ E.erase ρ₀, if via ρ'' = via ρ' then XB E N k Rn Rd ω ρ'' else 0

/-- `Rd 2⁶⁴` times the penalty, rounded up. -/
def pen : ℕ :=
  ∑ ρ' ∈ E.erase ρ₀,
    (cdiv (XB E N k Rn Rd ω ρ' ^ 2 * WN E N ω (via ρ'))
        (FX * massN E N k Rn Rd (via ρ') * (N ρ' - (via ρ').mult ρ') * ω ρ') +
      cdiv (XB E N k Rn Rd ω ρ' * XBv E N k Rn Rd ω ρ₀ via ρ' * WN E N ω (via ρ'))
        (FX * massN E N k Rn Rd (via ρ') * (N ρ₀ - (via ρ').mult ρ₀) * ω ρ₀))

/-- `Rd 2⁶⁴ ∑ M log W`, rounded down. -/
def A1 : ℕ := cSum E (fun κ => massN E N k Rn Rd κ * LLo (WN E N ω κ))

/-- `Rd 2⁶⁴ (R + k − 1) ∑ N log ω`, rounded up. -/
def A2 : ℕ := Tn k Rn Rd * ∑ ρ ∈ E, N ρ * LUp (ω ρ)

/-- `Rd 2⁶⁴ (R k log (k − 1) + k (k − 1) log (k − 2))`, rounded up. -/
def tgtN : ℕ := Rn * k * LUp (k - 1) + k * (k - 1) * Rd * LUp (k - 2)

/-- **The certificate test.** -/
def CertOK : Prop :=
  (∀ ρ ∈ E, 0 < ω ρ) ∧ ρ₀ ∈ E ∧
    cAll E (fun κ => 0 < massN E N k Rn Rd κ → 0 < WZ E N ω κ) ∧
    (∀ ρ' ∈ E.erase ρ₀, inFamE E (via ρ') = true ∧ 0 < massN E N k Rn Rd (via ρ') ∧
      (via ρ').mult ρ' < N ρ' ∧ (via ρ').mult ρ₀ < N ρ₀ ∧
      (XB E N k Rn Rd ω ρ' : ℤ) * WZ E N ω (via ρ') ≤
        ((ω ρ' * FX * massN E N k Rn Rd (via ρ') * (N ρ' - (via ρ').mult ρ') : ℕ) : ℤ) ∧
      (XBv E N k Rn Rd ω ρ₀ via ρ' : ℤ) * WZ E N ω (via ρ') ≤
        ((ω ρ₀ * FX * massN E N k Rn Rd (via ρ') * (N ρ₀ - (via ρ').mult ρ₀) : ℕ) : ℤ)) ∧
    tgtN k Rn Rd + A2 E N k Rn Rd ω + pen E N k Rn Rd ω ρ₀ via ≤ A1 E N k Rn Rd ω

instance : Decidable (CertOK E N k Rn Rd ω ρ₀ via) := by unfold CertOK; infer_instance

end

/-! ### Structures -/

/-- A structure: chain types `(n, a, b)` (`n = 0`: a loop) with their multiplicities. -/
abbrev SType := List ((ℕ × Bool × Bool) × ℕ)

/-- The loop role. -/
def loopRole : Role := (0, true, true, 0)

/-- The roles of a structure, in order. -/
def roleList (st : SType) : List Role :=
  st.flatMap fun x => if x.1.1 = 0 then [loopRole]
    else (List.range x.1.1).map fun i => (x.1.1, x.1.2.1, x.1.2.2, i)

/-- The multiplicity of a chain type. -/
def multOf (st : SType) (t : ℕ × Bool × Bool) : ℕ :=
  ((st.find? fun x => decide (x.1 = t)).map (·.2)).getD 0

/-- The number of colours of a role. -/
def Nst (st : SType) (ρ : Role) : ℕ :=
  if ρ.1 = 0 then (if ρ = loopRole then multOf st (0, true, true) else 0)
  else if ρ.2.2.2 < ρ.1 then multOf st (ρ.1, ρ.2.1, ρ.2.2.1) else 0

/-- The roles present. -/
def Est (st : SType) : Finset Role := (roleList st).toFinset

/-- Role weights from a list aligned with `roleList`. -/
def omOf (rs : List Role) (om : List ℕ) (ρ : Role) : ℕ := om.getD (rs.idxOf ρ) 1

/-- A class from tags (`0`: none, `i + 1`: the `i`-th role). -/
def clsOf (rs : List Role) (ab : ℕ × ℕ) : Cls :=
  if ab.1 = 0 then .oo
  else if ab.2 = 0 then .sing (rs.getD (ab.1 - 1) loopRole)
  else .pair (rs.getD (ab.1 - 1) loopRole) (rs.getD (ab.2 - 1) loopRole)

/-- Via classes from a tag list aligned with `roleList`. -/
def viaOf (rs : List Role) (vl : List (ℕ × ℕ)) (ρ : Role) : Cls :=
  clsOf rs (vl.getD (rs.idxOf ρ) (0, 0))

/-- The certificate test of a structure. -/
def StCert (k Rn Rd : ℕ) (st : SType) (om : List ℕ) (vl : List (ℕ × ℕ)) : Prop :=
  CertOK (Est st) (Nst st) k Rn Rd (omOf (roleList st) om) ((roleList st).headD loopRole)
    (viaOf (roleList st) vl)

instance (k Rn Rd : ℕ) (st : SType) (om : List ℕ) (vl : List (ℕ × ℕ)) :
    Decidable (StCert k Rn Rd st om vl) := by unfold StCert; infer_instance

theorem forall_mem_cons_of {α : Type*} {P : α → Prop} {a : α} {l : List α} (h : P a)
    (hl : ∀ c ∈ l, P c) : ∀ c ∈ a :: l, P c :=
  List.forall_mem_cons.2 ⟨h, hl⟩

theorem forall_mem_nil_of {α : Type*} (P : α → Prop) : ∀ c ∈ ([] : List α), P c := by simp

end Outerplanar.Wecc
