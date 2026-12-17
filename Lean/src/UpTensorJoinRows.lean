import UpTensorJoinList
namespace Erdos137.Calibration.Edge.Joint
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith ProbeCalculus Cone NumberField Finset Jets Profile
open Erdos137.Scalar.Frame.Cold Erdos137.Scalar.Frame.Cold.Shadow Erdos137.Scalar.Frame.Cold.Prior
open Erdos137.Scalar.Frame.Cold.Prior.Output
open scoped Classical BigOperators
noncomputable section
variable {K Λ σ : Type} [Field K] [NumberField K] {G n b : ℕ} {J : Sector}
variable (c : Fin b → Cut) (hc : ∀ u, J ≤ (c u).J)
    (U : Page K ((Fin G → Fin n)) b J) (M : Fin G → Factor K n) (d : ((Fin G → Fin n)) → ℝ)

def form (u : Fin b) : (((Fin G → Fin n)) → 𝓞 K) →ₗ[𝓞 K] (U.Ω → 𝓞 K) where
  toFun a x := ∑ j, a j * U.value x j u
  map_add' a b := by funext x; simp [add_mul,sum_add_distrib]
  map_smul' a b := by funext x; simp [mul_sum,mul_assoc]

theorem single (u : Fin b) (j : (Fin G → Fin n)) (x : U.Ω) :
    datum (m:=fun _ : Fin G => n) (form U u) j x = U.value x j u := by
  simp only [datum, form, LinearMap.coe_mk, AddHom.coe_mk]
  rw [sum_eq_single j]
  · simp
  · intro a _ ha; simp [Pi.single_eq_of_ne ha]
  simp

include hc in
theorem typed (u : Fin b) (j : (Fin G → Fin n)) : U.env.Typed (c u).J (datum (m:=fun _ : Fin G => n) (form U u) j) := by
  intro x y h
  rw [single,single]
  exact congrFun (congrFun ((U.typed.mono (hc u)) h) j) u

def row (a : Fin b × ((Fin G → Fin n))) : Query K (((Fin G → Fin n)) → Vec K b) J where
  g := {
    toFun := fun y => ∑ j, (∏ i, M i (a.2 i) (j i)) * y j a.1
    map_add' := by intros; simp [mul_add,sum_add_distrib]
    map_smul' := by
      intro x y
      simp only [Pi.smul_apply,smul_eq_mul,mul_sum,RingHom.id_apply]
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _ }
  cut := c a.1
  narrow := (hc a.1).trans (c a.1).le
  t := d a.2
  m := 0

def modrow (k : ℕ) (t : ℝ) (a : Fin b × ((Fin G → Fin n))) : Query K (((Fin G → Fin n)) → Vec K b) J where
  g := {toFun := fun y => y a.2 a.1, map_add' := by intros; rfl, map_smul' := by intros; rfl}
  cut := c a.1
  narrow := (hc a.1).trans (c a.1).le
  t := t
  m := k

omit [NumberField K] in
theorem modrow_row (k : ℕ) (t : ℝ) (a : Fin b × ((Fin G → Fin n))) (α : ((Fin G → Fin n)) → 𝓞 K) :
    OnRow α (modrow c hc k t a) := ⟨a.2, fun _ => rfl⟩

omit [NumberField K] in
theorem tensor_row (a : Fin b × ((Fin G → Fin n))) (α : ((Fin G → Fin n)) → 𝓞 K) {p : Fin G}
    (hp : M p = 1) (ha : ∀ i j, i p = j p → α i = α j) : OnRow α (row c hc M d a) := by
  refine ⟨a.2,fun y => ?_⟩
  simp only [row,LinearMap.coe_mk,AddHom.coe_mk,vary,Pi.smul_apply,smul_eq_mul,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : a.2 p = j p
  · rw [ha _ _ h,mul_left_comm]
  have hz : (∏ i, M i (a.2 i) (j i)) = 0 :=
    prod_eq_zero (mem_univ p) (by rw [hp,Matrix.one_apply,ite_eq_right h])
  rw [hz,zero_mul,zero_mul,mul_zero]

end
end Erdos137.Calibration.Edge.Joint
#print axioms Erdos137.Calibration.Edge.Joint.tensor_row
#print axioms Erdos137.Calibration.Edge.Joint.modrow_row
