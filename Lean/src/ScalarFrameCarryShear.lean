import ScalarFrameCarryTranslate
namespace Erdos137.Scalar.Frame.Cold.Prior.Carry
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Shadow
open Real (log)
open scoped Classical BigOperators
noncomputable section
variable {R F : Type} [CommRing R] [Field F]


namespace Shear
variable {A : Type} [CommRing A] {n d : ℕ} (hd : d ≤ n)


def project (U : Fin d → Fin n → A) (x : Fin n → A) (i : Fin d) : A :=
  x (i.castLE hd) + ∑ j : Fin n, if d ≤ j.val then U i j * x j else 0

def apply (U : Fin d → Fin n → A) (x : Fin n → A) (i : Fin n) : A :=
  if h : i.val < d then project hd U x ⟨i.val,h⟩ else x i

theorem inj (U : Fin d → Fin n → A) : Function.Injective (apply hd U) := by
  intro x y he
  have ht (i : Fin n) (hi : d ≤ i.val) : x i = y i := by
    simpa only [apply,dif_neg (not_lt.mpr hi)] using congrFun he i
  ext i
  by_cases hi : i.val < d
  · have hq := congrFun he i
    rw [apply,apply,dif_pos hi,dif_pos hi,project,project] at hq
    have heq : ∀ j : Fin n, (if d ≤ j.val then U ⟨i.val,hi⟩ j * x j else 0) =
        (if d ≤ j.val then U ⟨i.val,hi⟩ j * y j else 0) := by
      intro j
      split <;> first | rfl | rw [ht j (by assumption)]
    simp_rw [heq] at hq
    exact add_right_cancel hq
  exact ht i (le_of_not_gt hi)

theorem translate {x y : Fin n → A} {j : Fin n} (hj : d ≤ j.val)
    (hu : IsUnit (y j-x j)) (z : Fin d → A) :
    ∃ V : Fin d → Fin n → A, ∀ U, project hd (U+V) y - project hd (U+V) x =
      project hd U y - project hd U x + z := by
  obtain ⟨v,hv⟩ := hu
  refine ⟨fun i k => if k = j then z i * (↑v⁻¹:A) else 0,fun U => ?_⟩
  ext i
  have he (a : Fin n → A) :
      project hd (U + (fun i k => if k = j then z i * (↑v⁻¹:A) else 0)) a i =
      project hd U a i + z i * (↑v⁻¹:A) * a j := by
    simp only [project,Pi.add_apply,add_mul]
    have h1 : z i * (↑v⁻¹:A) * a j =
        ∑ k : Fin n, if k = j then z i * (↑v⁻¹:A) * a k else 0 := by simp
    rw [add_assoc,h1,← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h : k = j <;> simp [h,hj]
  simp only [Pi.sub_apply,Pi.add_apply,he]
  have hz : z i * (↑v⁻¹:A) * (y j - x j) = z i := by rw [← hv,mul_assoc,Units.inv_mul,mul_one]
  linear_combination hz

end Shear

end
end Erdos137.Scalar.Frame.Cold.Prior.Carry
