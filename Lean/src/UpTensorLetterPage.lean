import ScalarFramePriorRoute
import OAI.NumberTheory.Beal.Jets.Lower
import OAI.NumberTheory.Beal.Jets.PrismConstruction
import UpTensorLetterCost

namespace Erdos137.Calibration
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith ProbeCalculus Cone NumberField Finset Jets Profile
open scoped Classical BigOperators
noncomputable section
variable {P : Type} [Fintype P] [DecidableEq P] {m : P → ℕ} (p : P) (t : Fin (m p))
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [Profiles]
    (M : ∀ i, Matrix (Fin (m i)) (Fin (m i)) (𝓞 K))
open Erdos137.Scalar.Frame.Cold Erdos137.Scalar.Frame.Cold.Shadow Erdos137.Scalar.Frame.Cold.Prior
variable {b : ℕ} {J : Sector} (c : Fin b → Cut) (hc : ∀ u, J ≤ (c u).J)
    {R : Type} [Fintype R]
    (r : Fin (m p) → R → Query K (OtherWords p t → Vec K b) J)
    (U : Fin (m p) → Page K (OtherWords p t) b J)
    (W : WindowPrice.System K)

def rowQuery (d : Word m → ℝ) (i : Fin (m p)) (a : Fin b × OtherWords p t) :
    Query K (OtherWords p t → Vec K b) J where
  g := {
    toFun := fun y => ∑ h, oldRow p t M a.2 h * y h a.1
    map_add' := by intros; simp [mul_add,sum_add_distrib]
    map_smul' := by
      intro x y
      simp only [Pi.smul_apply,smul_eq_mul,mul_sum,RingHom.id_apply]
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _ }
  cut := c a.1
  narrow := (hc a.1).trans (c a.1).le
  t := d (plainWords p t (a.2,i))
  m := 0

def withPrefix (d : Word m → ℝ) (i : Fin (m p)) :=
  Sum.elim (r i) (rowQuery p t M c hc d i)

def values (i : Fin (m p)) (u : Fin b) (h : OtherWords p t) (x : (U i).Ω) :=
  (U i).value x h u

include hc in
theorem typed_values (i : Fin (m p)) (u : Fin b) (h : OtherWords p t) :
    (U i).env.Typed (c u).J (values p t U i u h) :=
  fun _ _ hxy => congrFun (congrFun (((U i).typed.mono (hc u)) hxy) h) u

def beforeRows (i : Fin (m p)) := (U i).marker + outputs (r i) (U i).typed
local instance pageFintype {Q : Type} (z : Page K Q b J) : Fintype z.Ω := Fintype.ofFinite _

theorem page_batch (d : Word m → ℝ) (i : Fin (m p)) :
    (U i).marker + outputs (withPrefix p t M c hc r d i) (U i).typed =
      letterBatch p t M (fun j => (U j).env) c (values p t U)
        (typed_values p t c hc U) (beforeRows p t r U) d i := by
  unfold letterBatch batch beforeRows outputs
  rw [Fintype.sum_sum_type,← add_assoc]
  simp only [withPrefix,Sum.elim_inl,Sum.elim_inr,Fintype.sum_prod_type]
  rfl

def pageScale (p : P) (t : Fin (m p)) (b : ℕ) (ω : ℝ) :=
  b * (Fintype.card (OtherWords p t) : ℝ) * ω

def pagePay (ω credit : ℝ) :=
  measured M c (letters p t (values p t U))
    (letters_typed p t (fun i => (U i).env) c _ (typed_values p t c hc U))
    (letterPrior p (fun i => (U i).env) (beforeRows p t r U)) W ω
    (𝔼 i, ((U i).base / pageScale p t b ω + credit))

theorem pagePay_eq (hp : M p = 1) (ω credit : ℝ) (d : Word m → ℝ) :
    pagePay p t M c hc r U W ω credit d =
      𝔼 i, ((U i).net W (withPrefix p t M c hc r d i) / pageScale p t b ω - credit) := by
  unfold pagePay
  rw [measured_letters p t M _ c _ _ _ W hp]
  refine expect_congr rfl fun i _ => ?_
  unfold letterNet Page.net
  rw [page_batch,sub_div,sub_sub]
  rfl

theorem pagePay_level (hp : M p = 1) (V : Fin (m p) → Page K (OtherWords p t) b J)
    (d : Word m → ℝ) (ω credit ρ : ℝ) (hs : 0 < pageScale p t b ω)
    (hr : ∀ i, Route W (withPrefix p t M c hc r d i) (U i) (V i) (ρ * pageScale p t b ω)) :
    pagePay p t M c hc r U W ω credit d - ρ ≤ pagePay p t M c hc r V W ω credit d := by
  haveI : Nonempty (Fin (m p)) := ⟨t⟩
  rw [pagePay_eq p t M c hc r U W hp,pagePay_eq p t M c hc r V W hp,
      ← expect_const (univ_nonempty (α:=Fin (m p))) ρ,← expect_sub_distrib]
  refine expect_le_expect fun i _ => ?_
  have h := div_le_div_of_nonneg_right ((hr i).level (Jets.lower K (Jets.prisms K))) hs.le
  rw [add_div,mul_div_cancel_right₀ _ hs.ne'] at h
  linarith only [h]

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.page_batch
#print axioms Erdos137.Calibration.pagePay_eq
#print axioms Erdos137.Calibration.pagePay_level
