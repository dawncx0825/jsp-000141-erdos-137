import LocalFlag
import GeomFrame
import ContactFinite
import ScalarTransfer

/- The two local pivot integrals in absolute, rather than log-p, units.
The factor of two on the integrated flag charge comes from the
quadratic base field. -/
namespace Erdos137.Relative
open Erdos364 Erdos364.CoverField NumberField Real Finset
open OAI.NumberTheory.Transcendence.Arith
noncomputable section

def pivotVolume (c d w : ℝ) :=
  (∫ t in (3/25:ℝ)..3/10, Mixed.orderOne c w t) +
  (∫ t in (3/10:ℝ)..1, Mixed.orderTwo c d w t)

theorem scaledVolume (c d w l : ℝ) (hl : 0 ≤ l) :
    pivotVolume (c*l) (d*l) (w*l) = (Mixed.net c d w + w*log 2)*l := by
  have h1 (t : ℝ) : Mixed.orderOne (c*l) (w*l) t = Mixed.orderOne c w t * l := by
    unfold Mixed.orderOne
    rw [min_mul_of_nonneg _ _ hl]
    congr 1 <;> ring
  have h2 (t : ℝ) : Mixed.orderTwo (c*l) (d*l) (w*l) t = Mixed.orderTwo c d w t * l := by
    unfold Mixed.orderTwo
    rw [min_mul_of_nonneg _ _ hl,min_mul_of_nonneg _ _ hl]
    congr 1
    · ring
    · congr 1; ring
  unfold pivotVolume Mixed.net
  simp_rw [h1,h2,intervalIntegral.integral_mul_const]
  ring

theorem primeVolume (n : ℕ) (p : Nat.Primes) :
    Mixed.weakPivot n p.val + scaleW n p * log 2 =
      pivotVolume (scaleC n p) (scaleD n p) (scaleW n p) := by
  unfold Mixed.weakPivot scaleW scaleC scaleD
  rw [scaledVolume _ _ _ _ (log_nonneg (by exact_mod_cast p.prop.one_lt.le))]
  ring

variable {E : Type} [Field E] [NumberField E] {n : ℕ}

def gainAt (n : ℕ) (v : FinitePlace E) :=
  let p := (place v).resPrime
  pivotVolume (scaleC n p) (scaleD n p) (scaleW n p)

def chargeAt (n : ℕ) (v : FinitePlace E) :=
  scaleW n (place v).resPrime * (log 2/2)

def pivotSum (E : Type) [Field E] [NumberField E] (n : ℕ) :=
  ∑ v ∈ represented E n, measure v * gainAt n v

def chargeSum (E : Type) [Field E] [NumberField E] (n : ℕ) :=
  ∑ v ∈ represented E n, measure v * chargeAt n v

def contactSum (E : Type) [Field E] [NumberField E] (n : ℕ) :=
  ∑ v ∈ represented E n, measure v * Mixed.contact (prime v)

theorem contactSum_eq (E : Type) [Field E] [NumberField E] (n : ℕ)
    (i : FinitePlace E → Fin 12) (hw : WedgeBound n i) :
    contactSum E n = Mixed.contact 2 + Mixed.contact 3 := by
  rw [contactSum,← slot_sum,← Mixed.Frame.sum_contact (n:=n)]
  exact (realFrame i hw).collapse Mixed.contact

theorem compareOfVolumes (i : FinitePlace E → Fin 12) (hw : WedgeBound n i)
    (h : pivotSum E n - 2*chargeSum E n ≤ 79/50*Mixed.pointHeight n +
      Mixed.archIntegral/2 + contactSum E n/2 + log 12/8 * (∫ t : ℝ, Mixed.profile t ^ 2)) :
    (realFrame i hw).WeakComparison := by
  let F := realFrame i hw
  refine ⟨fun v => gainAt n (slot E n v),fun v => Mixed.contact (F.below v),?_,?_,?_⟩
  · intro v
    exact (primeVolume n (place (slot E n v)).resPrime).le
  · intro p hp
    change (∑ v with F.below v = p, F.μ v * Mixed.contact (F.below v)) ≤ _
    apply le_of_eq
    calc
      _ = ∑ v with F.below v = p, F.μ v * Mixed.contact p := by
        apply sum_congr rfl
        intro v hv
        rw [(mem_filter.mp hv).2]
      _ = _ := by rw [← sum_mul,F.normalized p hp,one_mul]
  · rw [Mixed.archIntegral_eq,Mixed.orderSquare_eq,pivotSum,chargeSum,contactSum,
      ← slot_sum,← slot_sum,← slot_sum,Finset.mul_sum,← Finset.sum_sub_distrib] at h
    change (∑ v : Fin (slotCount E n), measure (slot E n v) *
      (gainAt n (slot E n v) - 2*scaleW n (place (slot E n v)).resPrime * (log 2/2))) ≤ _
    refine le_trans (le_of_eq ?_) h
    apply sum_congr rfl
    intro v _
    unfold chargeAt
    ring

end
end Erdos137.Relative
#print axioms Erdos137.Relative.primeVolume
#print axioms Erdos137.Relative.compareOfVolumes
