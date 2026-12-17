import UpChebMetricSelected
import UpChebPolarMoney
import UpTensorLocalRate
import UpPolarSpread

namespace Erdos137.Calibration
open Finset NumberField Erdos137.Scalar.Frame.Polar
open scoped Classical BigOperators
noncomputable section
variable {E P α β : Type} [Field E] [NumberField E] {n N : ℕ}
  {w : P → ℕ} (R : Ledger E P α β w)
  {σ : Type} [Fintype σ] [Nonempty σ]
  (U : Finset β) (l : β → σ) (q : β → α → Fin n → ℕ)
  (M : σ → Matrix (Fin n) (Fin n) (𝓞 E))

set_option linter.unusedSectionVars false
theorem jetRate_one (s : σ) (k : β) (hk : k ∈ U) (hl : l k = s)
    (hu : Set.InjOn l (U : Set β)) (i : Fin n) :
    jetRate R N U l q M s i =
      ∑ a ∈ R.slots k, pivotSum (M s) (selectors E (q k a)) N i * (R.D k a).len := by
  unfold jetRate
  rw [sum_eq_single_of_mem k hk,if_pos hl]
  intro u hne h
  exact if_neg fun he => h (hu hne hk (he.trans hl.symm))

variable [DecidableEq P]
  (L : Ledger E P α β (fun _ => n))
  (T : P → Matrix (Fin n) (Fin n) (𝓞 E))

theorem localJet_one (p : P) (k : β) (hk : k ∈ L.U) (hp : L.pos k = p)
    (hz : ∀ u ∈ L.U, u ≠ k → L.pos u = p → ∀ a ∈ L.slots u, ∀ j, L.q u a j = 0)
    (i : Fin n) :
    localJet (m:=fun _ => n) T L N p i =
      ∑ a ∈ L.slots k, pivotSum (T p) (selectors E (L.q k a)) N i * (L.D k a).len := by
  subst p
  unfold localJet
  rw [sum_eq_single_of_mem k hk,dif_pos rfl]
  · rfl
  intro u hu hne
  split
  · next he =>
      refine sum_eq_zero fun a ha => ?_
      rw [zero_slot N _ _ (hz u hu hne he a ha),zero_mul]
  · rfl

end
end Erdos137.Calibration

namespace Erdos137.Price.D5
open NumberField Finset Erdos137.Relative Erdos137.Up
open Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Polar
open OAI.NumberTheory.Transcendence.Arith Erdos137.Calibration
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {t : ℝ} (d : Mesh t)
    {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {n : ℕ} (q : Gal(E/ℚ) → ↥d.s → I → ℕ) (N : ℕ)
    (e : Fin (Fintype.card (I ⊕ Coordinates n J)) ≃ (I ⊕ Coordinates n J))

local notation "rk" => Fintype.card (I ⊕ Coordinates n J)
set_option quotPrecheck false
local notation "slots₀" => Gal(E/ℚ) × ↥d.s

def meshOrder (a : slots₀) : Fin (rk+rk) → ℕ :=
  transport e (outerOrder (Coordinates n J) (q a.1 a.2))

theorem meshOrder_le (hq : ∀ τ x i, q τ x i ≤ N) (a : slots₀) (i : Fin (rk+rk)) :
    meshOrder d q e a i ≤ N := by
  obtain ⟨j,rfl⟩ := (finSumFinEquiv (m:=rk) (n:=rk)).surjective i
  simp only [meshOrder,transport,Function.comp_apply,Equiv.symm_apply_apply]
  rcases j with j|j
  · simp only [Sum.elim_inl,Function.comp_apply,outerOrder]
    cases e j
    · exact hq _ _ _
    · exact Nat.zero_le _
  exact Nat.zero_le _

theorem mesh_pivots (M : Matrix (Fin (rk+rk)) (Fin (rk+rk)) (𝓞 E)) (i : Fin (rk+rk)) :
    (∑ a : slots₀, pivotSum M (selectors E (meshOrder d q e a)) N i * (d.band a.2).len) =
      physicalJet d q N e M i := by
  rw [Fintype.sum_prod_type]
  rfl

theorem jetRate_physical {P β : Type} {w : P → ℕ} (R : Ledger E P slots₀ β w)
    {σ : Type} [Fintype σ] [Nonempty σ] (U : Finset β) (l : β → σ)
    (M : σ → Matrix (Fin (rk+rk)) (Fin (rk+rk)) (𝓞 E))
    (s : σ) (k : β) (hk : k ∈ U) (hl : l k = s) (hu : Set.InjOn l (U : Set β))
    (ha : R.slots k = univ) (hd : ∀ a, (R.D k a).len = (d.band a.2).len) :
    jetRate R N U l (fun _ => meshOrder d q e) M s = physicalJet d q N e (M s) := by
  funext i
  rw [jetRate_one R U l _ M s k hk hl hu,ha]
  simp only [hd]
  exact mesh_pivots d q N e _ i

theorem localJet_physical {P β : Type} [DecidableEq P]
    (R : Ledger E P slots₀ β (fun _ => rk+rk))
    (M : P → Matrix (Fin (rk+rk)) (Fin (rk+rk)) (𝓞 E))
    (p : P) (k : β) (hk : k ∈ R.U) (hp : R.pos k = p)
    (hz : ∀ u ∈ R.U, u ≠ k → R.pos u = p → ∀ a ∈ R.slots u, ∀ j, R.q u a j = 0)
    (ha : R.slots k = univ) (hd : ∀ a, (R.D k a).len = (d.band a.2).len)
    (hq : R.q k = meshOrder d q e) :
    localJet (m:=fun _ => rk+rk) M R N p = physicalJet d q N e (M p) := by
  funext i
  rw [localJet_one R M p k hk hp hz,ha,hq]
  simp only [hd]
  exact mesh_pivots d q N e _ i

local notation "r₂" => (rk+rk)

/- The forward lane has a whole second alphabet of auxiliary letters.
Only the first half is tested, but all original reserve columns are kept. -/
theorem localJet_padded {P β : Type} [DecidableEq P]
    (R : Ledger E P slots₀ β (fun _ => r₂+r₂))
    (M : P → Matrix (Fin (r₂+r₂)) (Fin (r₂+r₂)) (𝓞 E))
    (p : P) (k : β) (hk : k ∈ R.U) (hp : R.pos k = p)
    (hz : ∀ u ∈ R.U, u ≠ k → R.pos u = p → ∀ a ∈ R.slots u, ∀ j, R.q u a j = 0)
    (ha : R.slots k = univ) (hd : ∀ a, (R.D k a).len = (d.band a.2).len)
    (hq : ∀ a, R.q k a = transport (Equiv.refl _) (meshOrder d q e a))
    (B : Matrix (Fin r₂) (Fin r₂) (𝓞 E)) (hm : M p = couple false B) (i : Fin r₂) :
    localJet (m:=fun _ => r₂+r₂) M R N p (i.castAdd r₂) = physicalJet d q N e B i := by
  rw [localJet_one R M p k hk hp hz,ha,hm,← mesh_pivots]
  refine sum_congr rfl fun a _ => ?_
  rw [hd,hq]
  exact congrArg (· * (d.band a.2).len) (pure_pivot (Equiv.refl _) B (meshOrder d q e a) N i)

end
end Erdos137.Price.D5
#print axioms Erdos137.Price.D5.jetRate_physical
#print axioms Erdos137.Price.D5.localJet_physical
#print axioms Erdos137.Price.D5.localJet_padded

