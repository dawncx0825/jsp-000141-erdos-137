import PriceCapacity
import PriceWalk

namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {b : Budget p} (P : Prism p K)
  {α : Type} [Fintype α] (σ : α → Jets.Slot p K) (m : α → ℕ)

def activeSet (m : α → ℕ) := univ.filter (fun i => 0 < m i)

theorem count_active :
    massOrder (activeSet m) m = ∑ i, (m i:ℝ) := by
  exact sum_subset (subset_univ _) fun i _ hi =>
    Nat.cast_eq_zero.mpr (Nat.eq_zero_of_not_pos (fun h => hi (mem_filter.mpr ⟨mem_univ i,h⟩)))

theorem active_pairs :
    pairs P (activeSet m) σ m =
      Scalar.contact (fun i j => P.w (σ i) (P.eta (σ j))) (fun i => (m i:ℝ)) := by
  simp only [pairs,Scalar.contact,Scalar.contactForm,mul_sum,interaction,activeSet,sum_filter]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  split
  next _ =>
    refine sum_congr rfl fun j _ => ?_
    split
    · rfl
    next hh => simp [Nat.eq_zero_of_not_pos hh]
  next hh => simp [Nat.eq_zero_of_not_pos hh]

variable {P σ m} (T : Frame L P b) (I : Sector) {g : Strip b} {D : Band}

theorem full_cap (hs : ∀ i, (σ i).1 ≤ b.shifts) (hj : ∀ i, 2*m i ≤ b.n)
    (hi : Function.Injective σ)
    (hg : g.High D (Scalar.contact (fun i j => P.w (σ i) (P.eta (σ j))) (fun i => (m i:ℝ)))) :
    (assembled T I (activeSet m) σ m g).cap =
      (∑ i, (m i:ℝ)) * g.area -
        D.width * Scalar.contact (fun i j => P.w (σ i) (P.eta (σ j))) (fun i => (m i:ℝ)) := by
  rw [← active_pairs] at hg
  rw [assembled_cap (S:=activeSet m) T I (fun i _ => hs i) (fun i _ => hj i) (fun _ h => (mem_filter.mp h).2)
    hi.injOn hg,count_active,active_pairs]

section actual
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  [Algebra K E] [IsGalois ℚ K] {M : ℕ} [NeZero M] {ζ : E}
  (hζ : IsPrimitiveRoot ζ M) (hm : M.Prime)
  (hg : IntermediateField.adjoin K ({ζ} : Set E) = ⊤) (hu : Up.good K M)
  (v : FinPlace E) {B : Budget v.resPrime} {Q : Prism v.resPrime E}
  (R : Frame L Q B) {d : ℕ} {g : Strip B}

include hm hg hu in
theorem charge_cap (X t : ℝ) (S : Actual E) (hs : d ≤ B.shifts)
    (hj : ∀ i, 2 * marks v d X t S i ≤ B.n)
    (hh : g.High D (chargeAt hζ X S v d t)) :
    (assembled R I (activeSet (marks v d X t S)) (realSlot v) (marks v d X t S) g).cap =
      (∑ i, (marks v d X t S i:ℝ)) * g.area - D.width * chargeAt hζ X S v d t := by
  have hk : kernel hζ v (D:=d) =
      (fun i j => Q.w (realSlot v i) (Q.eta (realSlot v j))) :=
    funext fun i => funext fun j => kernel_eq hζ hm hg hu v Q i j
  rw [chargeAt,hk] at hh ⊢
  exact full_cap R I (fun i => (Nat.le_of_lt_succ i.1.isLt).trans hs) hj (realSlot_inj v) hh

end actual
end
end Erdos137.Price
#print axioms Erdos137.Price.charge_cap
