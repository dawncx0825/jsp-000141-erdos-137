import ScalarFrameLiveDue
import ScalarFrameCharge

namespace Erdos137.Scalar.Frame.Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Erdos137.Price Erdos137.Up
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset
open scoped Classical
noncomputable section
variable {K I J : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {t : ℝ} (m : Mesh t) {p : Nat.Primes} (σ : Gal(K/ℚ) → K →+* ℂ_[p])
  {w : ℝ} (hw : 0 < w)

abbrev MeshSlot (K : Type) [Field K] [NumberField K] {t : ℝ} (m : Mesh t) :=
  Gal(K/ℚ) × ↥m.s

def zone (w : ℝ) (hw : 0 < w) : Band :=
  ⟨w,w*t,hw,lt_mul_of_one_lt_right hw ((m.lt _ m.start).trans_le (m.top _ m.start))⟩

theorem fits_zone (x : ↥m.s) : (m.band x).scale w hw ≤ zone m w hw := by
  rw [Band.le_iff]
  exact ⟨le_mul_of_one_le_right hw.le (m.ge _ x.property),
    mul_le_mul_of_nonneg_left (m.top _ x.property) hw.le⟩

theorem zone_sep (hin : Function.Injective σ) :
    (Set.univ : Set (MeshSlot K m)).Pairwise fun i j => σ i.1 = σ j.1 →
      Disjoint (((m.band i.2).scale w hw) : Set ℝ) ((m.band j.2).scale w hw : Set ℝ) := by
  intro i _ j _ hne h
  refine Set.disjoint_left.mpr fun r hi hj => ?_
  have e : i.2 ≠ j.2 := fun he => hne (Prod.ext (hin h) he)
  have hx := (Band.mem_scale _ _ _).mp hi
  have hy := (Band.mem_scale _ _ _).mp hj
  exact (m.separation e).elim (fun h => hx.2.not_ge (h.trans hy.1))
    (fun h => hy.2.not_ge (h.trans hx.1))

variable {n : ℕ} (o : Option J → ℕ)
  (r : Gal(K/ℚ) → ↥m.s → FeeIndex I n J → ℕ)

def weight (i : FeeIndex I n J) : ℝ :=
  ∑ τ, ∑ x, (r τ x i : ℝ) * (m.band x).len

theorem row_block (c : Option J) :
    let key := pureKey I n o
    (∑ i, if key (arrange key i) = o c+1 then weight m r i else 0) = deductions m o r c := by
  intro key
  unfold weight deductions
  trans ∑ i, ∑ τ, ∑ x,
      (if key (arrange key i) = o c+1 then (r τ x i:ℝ) else 0) * (m.band x).len
  · refine sum_congr rfl fun i _ => ?_
    by_cases e : key (arrange key i) = o c+1 <;> simp [e]
  rw [sum_comm]
  refine sum_congr rfl fun τ _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun x _ => (sum_mul _ _ _).symm

end
end Erdos137.Scalar.Frame.Polar
