import UpPolarTotals
import UpTensorLengths
import UpChebMetricArch

namespace Erdos137.Price.D5
open NumberField Finset Matrix Erdos137.Relative Erdos137.Up
open Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Polar
open OAI.NumberTheory.Transcendence.Arith Erdos364.Relative
open scoped Classical
noncomputable section
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra F E]
  {α : Type} [Fintype α] {m : α → ℕ} {k N : ℕ} (f : Flag F)
set_option linter.unusedSectionVars false
variable (b : (Whole m k) → ℝ) (R : (Whole m k) → (Coordinates (2*N) (Whole m k)) → E) (z : (Whole m k) → ℕ)
  (A : (Coordinates (2*N) (Whole m k)) → (Coordinates (2*N) (Whole m k)) → 𝓞 E)
  (hi : ∀ (i : Whole m k) (j : (Coordinates (2*N) (Whole m k))), IsIntegral ℤ ((z i:E)*R i j)) (o : Option (Whole m k) → ℕ)

variable [IsGalois ℚ E] [IsTotallyComplex E] {u : E} (hu : u^2=3)
  (a : ℕ) (j : FinitePlace E → Fin 12)
  (ho : Function.Injective o)
  {M X : ℕ} [NeZero M] {ζ : E} (hζ : IsPrimitiveRoot ζ M) {t : ℝ}
  (U : (Whole m k) → Actual E) (top : Option (Whole m k) → ℝ) (H c : ℝ)

omit [IsTotallyComplex E] in
theorem panel_budget (hx : 1 ≤ (X:ℝ)) :
    (∑ x, top x * budgetB (Module.finrank ℚ E) (2*N) (Trace.profile X)
      (fun i => packet hζ 1 t (U i)) x) = panelMass (t:=t) N X U top := by
  rw [panelMass_eq hζ N X U hx, Fintype.sum_option,add_comm]
  exact congrArg₂ (· + ·) (sum_congr rfl fun i _ => mul_comm ..) (mul_comm ..)

def purePrice (μ : (E →+* ℂ) → ((GraphIndex (Whole m k) (Coordinates (2*N) (Whole m k))) ⊕ (Coordinates (2*N) (Whole m k))) → ℝ) :=
  let s := (scheduled hu a j (2*N) o).scale (fun w => rawGraph w b R z A) z 1
  commonFee H c μ +
    predict (2*N) (Module.finrank ℚ E) (Trace.profile X) (fun i => packet hζ 1 t (U i))
      s c top

def mixedPrice (ν : (E →+* ℂ) → ((GraphIndex (Whole m k) (Coordinates (2*N) (Whole m k))) ⊕ (Coordinates (2*N) (Whole m k))) → ℝ) :=
  ∑ σ, feeAt (panelDepth top H (2*N) f (GraphIndex (Whole m k) (Coordinates (2*N) (Whole m k)))) (ν σ) c

include ho in
theorem prediction (hx : 1 ≤ (X:ℝ))
    (ν μ : (E →+* ℂ) → ((GraphIndex (Whole m k) (Coordinates (2*N) (Whole m k))) ⊕ (Coordinates (2*N) (Whole m k))) → ℝ)
    (hv : ∀ σ, Tracks (panelMatrix f b R z A hi σ) (hotKey o (GraphIndex (Whole m k) (Coordinates (2*N) (Whole m k))) (2*N)) (ν σ))
    (hm : ∀ σ, Tracks (standardMatrix b R z A hi σ) (pureKey (GraphIndex (Whole m k) (Coordinates (2*N) (Whole m k))) (2*N) o) (μ σ)) :
    mixedPrice f top H c ν -
      purePrice (X:=X) (t:=t) b R z A o hu a j hζ U top H c μ =
    localBill b R z A hi o f + panelMass (t:=t) N X U top := by
  have h := standard_fee b R z A hi o hu a j ho μ hm (Trace.profile X)
    (fun i => packet hζ 1 t (U i)) top H c
  dsimp only at h
  rw [panel_budget (t:=t) (N:=N) hζ U top hx] at h
  have e := fee_change f b R z A hi o ho ν μ hv hm top H c
  unfold mixedPrice purePrice
  dsimp only
  linear_combination e + h
end
end Erdos137.Price.D5
#print axioms Erdos137.Price.D5.prediction
namespace Erdos137.Price.D5
open NumberField Finset Matrix Erdos137.Relative Erdos137.Up
open Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Polar
open OAI.NumberTheory.Transcendence.Arith Erdos364.Relative
open scoped Classical
noncomputable section
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra F E]
  {γ J : Type} [Fintype γ] [Fintype J] [DecidableEq γ] [DecidableEq J]
  {n : ℕ} {o : Option J → ℕ} {f : Flag F}
  {top : Option J → ℝ} {H c : ℝ}
set_option linter.unusedSectionVars false
variable (ho : Function.Injective o) (h : Pace o top H c) (hw : (n:ℝ)/2 * f.w ≤ c)

include h hw in
theorem panel_near (i : Coordinates n J) :
    top (part i) - c ≤ panelDepth top H n f γ (.inr i) ∧
    panelDepth top H n f γ (.inr i) ≤ top (part i) + c := by
  cases i with
  | inl i =>
    obtain ⟨hl,hr⟩ := top_le f n (top none) i
    change top none - c ≤ weightedTop f n (top none) i ∧
      weightedTop f n (top none) i ≤ top none + c
    constructor <;> linarith only [hl,hr,hw]
  | inr j =>
    change top (some j) - c ≤ top (some j) ∧ top (some j) ≤ top (some j) + c
    constructor <;> linarith only [h.nn]

include ho h hw in
theorem panel_order (x y : γ ⊕ Coordinates n J) (he : hotKey o γ n x ≤ hotKey o γ n y) :
    panelDepth top H n f γ y ≤ panelDepth top H n f γ x := by
  rcases x with i|i
  · exact (h.panel hw y).2
  rcases y with j|j
  · cases i <;> simp [hotKey,start] at he
  have hs : o (part i) ≤ o (part j) := by
    have hu := (hot_cut o (Sum.inr j : γ ⊕ Coordinates n J) (o (part j)+1)).mpr
      (show o (part j)+1 < o (part j)+1+1 from Nat.lt_succ_self _)
    have hl : o (part i)+1 < o (part j)+1+1 :=
      (hot_cut o (.inr i) _).mp (he.trans_lt hu)
    omega
  rcases hs.eq_or_lt with ha|ha
  · have hp := ho ha
    rcases i with i|i <;> rcases j with j|j <;> simp [part] at hp
    · simp only [hotKey,Sum.elim_inr,Sum.elim_inl] at he
      have hi : (j.val:ℝ) ≤ i.val := by exact_mod_cast (show j.val ≤ i.val by omega)
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (sub_le_sub_right hi _) f.w_nonneg)
    · subst j; exact le_rfl
  have hl := (panel_near (γ:=γ) h hw i).1
  have hr := (panel_near (γ:=γ) h hw j).2
  exact hr.trans ((show top (part j)+c ≤ top (part i)-c by
    linarith only [h.spaced _ _ ha,h.nn]).trans hl)

include ho h hw in
theorem panel_antitone (d : ℝ) :
    Antitone (fun i => d + panelDepth top H n f γ (arrange (hotKey o γ n) i)) :=
  fun _ _ he => add_le_add le_rfl (panel_order ho h hw _ _ (arrange_mono _ he))

end
end Erdos137.Price.D5
#print axioms Erdos137.Price.D5.panel_antitone
namespace Erdos137.Price.D5
open NumberField Finset Matrix Erdos137.Relative Erdos137.Up
open Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Polar
open scoped Classical
noncomputable section
variable {E γ J : Type} [Field E] [NumberField E]
  [Fintype γ] [Fintype J] [DecidableEq γ] [DecidableEq J] {n : ℕ}

theorem scaled_fee (M : Matrix (γ ⊕ Coordinates n J) (γ ⊕ Coordinates n J) (𝓞 E)) (s : (γ ⊕ Coordinates n J) → ℝ)
    (key : (γ ⊕ Coordinates n J) → ℕ) (hs : ∀ i, 0 < s i) (hm : M.det = 1)
    (W : ℝ) (ν : Fin (Fintype.card (γ ⊕ Coordinates n J)) → (E →+* ℂ) → ℝ)
    (h : ∀ σ l, logNorm (Reverse.front
      (Cold.squareRows (M.submatrix (arrange key) id) (arrange key) σ
        (fun i => Real.exp W * s i)) l) =
      ∑ i : Reverse.Before (Fintype.card (γ ⊕ Coordinates n J)) l, Real.log (ν i.val σ)) :
    ∃ μ : (E →+* ℂ) → (γ ⊕ Coordinates n J) → ℝ, (∀ σ, Tracks (matrixAt M σ s) key (μ σ)) ∧
      ∀ (v : (γ ⊕ Coordinates n J) → ℝ) (t : ℝ),
       (∑ i, v (arrange key i) * ∑ σ, (Real.log (ν i σ) + t)) =
       ∑ σ, feeAt v (μ σ) (W+t) := by
  let μ (σ : E →+* ℂ) (i : (γ ⊕ Coordinates n J)) := Real.log (ν ((arrange key).symm i) σ) - W
  refine ⟨μ,fun σ => scale_tracks M σ s key hs hm W (fun i => ν i σ) (h σ),?_⟩
  intro v t
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  rw [feeAt,← Equiv.sum_comp (arrange key) (fun i => v i * (μ σ i + (W+t)))]
  simp [μ,← add_assoc]

end
end Erdos137.Price.D5
#print axioms Erdos137.Price.D5.scaled_fee

namespace Erdos137.Price.D5
open NumberField Finset Matrix Erdos137.Relative Erdos137.Up
open Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Polar
open OAI.NumberTheory.Transcendence.Arith Erdos364.Relative
open scoped Classical
noncomputable section
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra F E]
  {T : Type} [Fintype T] [DecidableEq T]
  (M : Matrix T T (𝓞 E)) (s : (E →+* ℂ) → T → ℝ) (key : T → ℕ)
set_option linter.unusedSectionVars false
open Reverse

def orderedMatrix := M.submatrix (arrange key) (arrange key)
def orderedSizes (σ : E →+* ℂ) := s σ ∘ arrange key

theorem ordered_unit (hM : M.det = 1) : IsUnit (orderedMatrix M key) := by
  rw [orderedMatrix,isUnit_iff_isUnit_det,det_submatrix_equiv_self,hM]
  exact isUnit_one

def feeRow (σ : E →+* ℂ) (i : T) : ℝ :=
  let e := arrange key
  let U := (matrixAt M σ (s σ)).submatrix e e
  let a := (e.symm i).val
  logNorm (Reverse.front U (a+1)) - logNorm (Reverse.front U a)

theorem tracks_feeRow (hs : ∀ σ i, 0 < s σ i) (hM : M.det = 1) (σ : E →+* ℂ) :
    Tracks (matrixAt M σ (s σ)) key (feeRow M s key σ) := by
  let e := arrange key
  let U := (matrixAt M σ (s σ)).submatrix e e
  have hu : U.det ≠ 0 := by
    unfold U
    rw [matrixAt_eq]
    apply Cold.square_ne _ _ _ _ (hs σ)
    change (M.submatrix e e).det ≠ 0
    rw [det_submatrix_equiv_self,hM]; exact one_ne_zero
  obtain ⟨ν,hν,_⟩ := front_shift U hu 0
  have hx : feeRow M s key σ = fun i => ν (e.symm i) := by
    have hh (l : ℕ) : logNorm (Reverse.front U l) =
        ∑ i : Fin (Fintype.card T), if i.val < l then ν i else 0 := by
      rw [hν,← sum_filter]
      exact (sum_subtype (p:=fun i : Fin (Fintype.card T) => i.val < l)
        (univ.filter fun i => i.val < l) (by simp) ν).symm
    funext i
    change logNorm (Reverse.front U ((e.symm i).val+1)) -
      logNorm (Reverse.front U (e.symm i).val) = _
    rw [hh,hh,← sum_sub_distrib,sum_eq_single_of_mem (e.symm i) (mem_univ _)]
    · simp
    intro j _ hj
    have he : (j.val < (e.symm i).val+1) = (j.val < (e.symm i).val) := by
      simp only [eq_iff_iff]; omega
    simp only [he,sub_self]
  rw [hx]
  exact tracks_of_front _ _ ν hν

theorem gamma_feeRow (σ : E →+* ℂ) (i : Fin (Fintype.card T)) :
    Calibration.gamma (m:=fun _ : Unit => Fintype.card T)
      (fun _ => orderedMatrix M key) (fun τ _ => orderedSizes s key τ) σ () i =
    feeRow M s key σ (arrange key i) := by
  let e := arrange key
  have he : Cold.squareRows (orderedMatrix M key) (Equiv.refl _) σ (orderedSizes s key σ) =
      (matrixAt M σ (s σ)).submatrix e e := by
    ext j k
    simp only [matrixAt,Cold.squareRows,submatrix_apply,mul_diagonal]
    rfl
  simp only [Calibration.gamma,Calibration.fronts,feeRow,he]
  rw [(arrange key).symm_apply_apply i]

end
end Erdos137.Price.D5
#print axioms Erdos137.Price.D5.tracks_feeRow
#print axioms Erdos137.Price.D5.gamma_feeRow
namespace Erdos137.Price.D5
open NumberField Finset Matrix Erdos137.Relative Erdos137.Up
open Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Polar
open OAI.NumberTheory.Transcendence.Arith Erdos364.Relative
open scoped Classical
noncomputable section
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra F E]
  {α : Type} [Fintype α] {m : α → ℕ} {k N : ℕ} (f : Flag F)
set_option linter.unusedSectionVars false
variable (b : (Whole m k) → ℝ) (R : (Whole m k) → (Coordinates (2*N) (Whole m k)) → E) (z : (Whole m k) → ℕ)
  (A : (Coordinates (2*N) (Whole m k)) → (Coordinates (2*N) (Whole m k)) → 𝓞 E)
  (hi : ∀ (i : Whole m k) (j : (Coordinates (2*N) (Whole m k))), IsIntegral ℤ ((z i:E)*R i j)) (o : Option (Whole m k) → ℕ)

variable [IsGalois ℚ E] [IsTotallyComplex E] {u : E} (hu : u^2=3)
  (a : ℕ) (j : FinitePlace E → Fin 12)
  (ho : Function.Injective o)
  {M X : ℕ} [NeZero M] {ζ : E} (hζ : IsPrimitiveRoot ζ M) {t : ℝ}
  (U : (Whole m k) → Actual E) (top : Option (Whole m k) → ℝ) (H c : ℝ)

def hotRates := feeRow (Matrix.of (hotRows f (graphRows R z A hi))) (baseSizes E (Coordinates (2*N) (Whole m k)) b) (hotKey o (GraphIndex (Whole m k) (Coordinates (2*N) (Whole m k))) (2*N))
def pureRates := feeRow (pureMatrix (graphRows R z A hi)) (baseSizes E (Coordinates (2*N) (Whole m k)) b) (pureKey (GraphIndex (Whole m k) (Coordinates (2*N) (Whole m k))) (2*N) o)

set_option maxHeartbeats 550000 in
include ho in
theorem actual_prediction (hx : 1 ≤ (X:ℝ)) :
    mixedPrice f top H c (hotRates f b R z A hi o) -
      purePrice (X:=X) (t:=t) b R z A o hu a j hζ U top H c (pureRates b R z A hi o) =
    localBill b R z A hi o f + panelMass (t:=t) N X U top :=
  by
  apply prediction (t:=t) f b R z A hi o hu a j ho hζ U top H c hx
  · unfold hotRates panelMatrix
    apply tracks_feeRow
    · exact fun _ _ => Real.exp_pos _
    convert hot_det f (graphRows R z A hi) using 1 <;> congr! 4
  unfold pureRates standardMatrix
  apply tracks_feeRow
  · exact fun _ _ => Real.exp_pos _
  convert pure_det (graphRows R z A hi) using 1 <;> congr! 4

end
end Erdos137.Price.D5
#print axioms Erdos137.Price.D5.actual_prediction

namespace Erdos137.Price.D5
open NumberField Finset Matrix Erdos137.Relative Erdos137.Up
open Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Polar
open OAI.NumberTheory.Transcendence.Arith Erdos364.Relative
open scoped Classical
noncomputable section
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra F E]
  {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {n : ℕ} (L : I → Coordinates n J → 𝓞 E) (o : Option J → ℕ)
set_option linter.unusedSectionVars false
open Module Clear

theorem empty_flag : flagBelow E (n+1) o 0 = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  change x = 0
  exact funext fun i => hx i (Nat.zero_le _)

theorem empty_cost (q : I → ℕ) (k : ℕ)
    (h : LinearIndependent E (fun i : Live q (k+1) => coeRows L i.val)) :
    sectionDim (pureMatrix L) (pureKey I n o)
      (selectors E (outerOrder (Coordinates n J) q) (k+1)) 1 = 0 := by
  rw [section_dim L o q k 0,pure_rank _ _ _ h,empty_flag,inf_bot_eq]
  simp

theorem empty_initial (q : I → ℕ) (k : ℕ) :
    sectionDim (pureMatrix L) (pureKey I n o)
      (selectors E (outerOrder (Coordinates n J) q) (k+1)) 0 = 0 := by
  have he : {i | pureKey I n o i < 0} = ∅ := Set.eq_empty_of_forall_notMem
    (fun i => Nat.not_lt_zero _)
  unfold sectionDim
  erw [he,Set.image_empty,fieldSpan,fieldSpan,Set.image_empty,Submodule.span_empty,inf_bot_eq]
  simp [fieldSpan]

theorem zero_item (q : I → ℕ) (N : ℕ)
    (h : ∀ k, LinearIndependent E (fun i : Live q (k+1) => coeRows L i.val)) :
    (∑ i, if pureKey I n o (arrange (pureKey I n o) i) = 0 then item L o q N i else 0) = 0 := by
  unfold item
  rw [grouped_sum (pureMatrix L) _ _ (arrange_mono _)]
  exact sum_eq_zero fun k _ => by rw [empty_cost L o q k (h k),empty_initial,sub_zero]

variable [IsGalois ℚ E] {t : ℝ} (m : Mesh t) (q : Gal(E/ℚ) → ↥m.s → I → ℕ)
    (N : ℕ)
theorem serial_zero
    (h : ∀ σ x k, LinearIndependent E (fun i : Live (q σ x) (k+1) => coeRows L i.val)) :
    (∑ i, if pureKey I n o (arrange (pureKey I n o) i) = 0 then
      serialWeight m L o q N i else 0) = 0 := by
  let key := pureKey I n o
  trans ∑ i, ∑ σ, ∑ x, (if key (arrange key i) = 0 then item L o (q σ x) N i else 0) *
    (m.band x).len
  · refine sum_congr rfl fun i _ => ?_
    by_cases e : key (arrange key i) = 0 <;> simp [serialWeight,key] at e ⊢
  rw [sum_comm]
  refine sum_eq_zero fun σ _ => ?_
  rw [sum_comm]
  exact sum_eq_zero fun x _ => by rw [← sum_mul,zero_item L o _ N (h σ x),zero_mul]

def Deductions (B : Option J → ℝ) (p : FeeIndex I n J → ℝ) :=
  let key := pureKey I n o
  (∑ i, if key (arrange key i) = 0 then p i else 0) = 0 ∧
  ∀ x, (∑ i, if key (arrange key i) = o x+1 then p i else 0) = B x

theorem serial_deductions [OAI.NumberTheory.Beal.Profiles]
    (h : ∀ σ x k, LinearIndependent E (fun i : Live (q σ x) (k+1) => coeRows L i.val))
    (B : Option J → ℝ) (he : pureBeta m N o (coeRows L) q = B) :
    Deductions o B (serialWeight m L o q N) :=
  ⟨serial_zero L o m q N h,fun x => (serial_block m L o q N x).trans (congrFun he x)⟩

theorem Deductions.pay {B : Option J → ℝ} {p : FeeIndex I n J → ℝ}
    (h : Deductions o B p) (ho : Function.Injective o)
    (top : Option J → ℝ) (H : ℝ) :
    (∑ i, paceDepth I n top H (arrange (pureKey I n o) i) * p i) = ∑ x, top x * B x := by
  let key := pureKey I n o
  let e := arrange key
  let r (i) := p (e.symm i)
  have hh (l : ℕ) : (∑ i, if key i = l then r i else 0) =
      ∑ i, if key (e i) = l then p i else 0 := by
    rw [← Equiv.sum_comp e (fun i => if key i = l then r i else 0)]
    simp [r]
  have hz : (∑ i, r (.inl i)) = 0 := by
    have z := (hh 0).trans h.1
    simpa [Fintype.sum_sum_type,key,pureKey] using z
  have hb (x) := (hh (o x + 1)).trans (h.2 x)
  have hp := pace_sum o ho top H r
  rw [hz,mul_zero,zero_add,← Equiv.sum_comp e (fun i => paceDepth I n top H i * r i)] at hp
  simp only [show ∀ i, r (e i) = p i from fun i => congrArg p (e.symm_apply_apply i)] at hp
  exact hp.trans (sum_congr rfl fun x _ => congrArg (top x * ·) (hb x))
end
end Erdos137.Price.D5
#print axioms Erdos137.Price.D5.serial_deductions
#print axioms Erdos137.Price.D5.Deductions.pay

namespace Erdos137.Price.D5
open NumberField Finset Matrix Erdos137.Relative Erdos137.Up
open Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Polar
open OAI.NumberTheory.Transcendence.Arith Erdos364.Relative
open scoped Classical
noncomputable section
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra F E]
  {T : Type} [Fintype T] [DecidableEq T]
  (M : Matrix T T (𝓞 E)) (s : (E →+* ℂ) → T → ℝ) (key : T → ℕ)
set_option linter.unusedSectionVars false
open Calibration

def gain (B : ℝ) (i : Fin (Fintype.card T)) :=
  B + ∑ σ : E →+* ℂ, Calibration.gamma (m:=fun _ : Unit => Fintype.card T)
      (fun _ => orderedMatrix M key) (fun τ _ => orderedSizes s key τ) σ () i

theorem gain_at {P : Type} {m : P → ℕ} (p : P) (e : m p = Fintype.card T)
    (A : ∀ a, Matrix (Fin (m a)) (Fin (m a)) (𝓞 E))
    (S : (E →+* ℂ) → ∀ a, Fin (m a) → ℝ)
    (ha : A p = (orderedMatrix M key).submatrix (Fin.cast e) (Fin.cast e))
    (hs : ∀ σ, S σ p = orderedSizes s key σ ∘ Fin.cast e)
    (B : ℝ) (i : Fin (m p)) :
    B + (∑ σ : E →+* ℂ, Calibration.gamma A S σ p i) =
      gain M s key B (Fin.cast e i) := by
  unfold gain
  refine congrArg (B + ·) (sum_congr rfl fun σ _ => ?_)
  simp only [Calibration.gamma,Calibration.fronts,ha,hs]
  clear ha hs
  generalize m p = n at e i ⊢
  subst n
  rfl

theorem main_fee (B : ℝ) (w : T → ℝ) (p : Fin (Fintype.card T) → ℝ) :
    mainBill (w ∘ arrange key) (gain M s key B) p =
      (∑ σ, ∑ i, w i * feeRow M s key σ i) + B * (∑ i, w i) -
      ∑ i, w (arrange key i) * p i := by
  unfold mainBill gain
  simp only [gamma_feeRow,Function.comp_apply,mul_sub,mul_add,mul_sum,sum_sub_distrib,
    sum_add_distrib]
  rw [sum_comm (f:=fun σ i => w i * feeRow M s key σ i),add_comm _ (∑ i, B*w i)]
  congr 1
  refine congrArg₂ (· + ·) ?_ ?_
  · simpa only [mul_comm B] using Equiv.sum_comp (arrange key) (fun i => w i * B)
  exact Equiv.sum_comp (arrange key) (fun i => ∑ σ, w i * feeRow M s key σ i)

end
end Erdos137.Price.D5
#print axioms Erdos137.Price.D5.main_fee
namespace Erdos137.Price.D5
open NumberField Finset Matrix Erdos137.Relative Erdos137.Up
open Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Polar
open OAI.NumberTheory.Transcendence.Arith Erdos364.Relative
open scoped Classical
noncomputable section
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra F E]
  {α : Type} [Fintype α] {m : α → ℕ} {k N : ℕ} (f : Flag F)
set_option linter.unusedSectionVars false
variable (b : Whole m k → ℝ) (R : Whole m k → Coordinates (2*N) (Whole m k) → E)
  (z : Whole m k → ℕ)
  (A : Coordinates (2*N) (Whole m k) → Coordinates (2*N) (Whole m k) → 𝓞 E)
  (hi : ∀ (i : Whole m k) (j : Coordinates (2*N) (Whole m k)), IsIntegral ℤ ((z i:E)*R i j))
  (o : Option (Whole m k) → ℕ) (ho : Function.Injective o)
  [IsGalois ℚ E] {M X : ℕ} [NeZero M] {ζ : E} (hζ : IsPrimitiveRoot ζ M) {t : ℝ}
  (U : Whole m k → Actual E) (top : Option (Whole m k) → ℝ) (H B : ℝ)
open Calibration

def hotHeight := panelDepth top H (2*N) f (GraphIndex (Whole m k) (Coordinates (2*N) (Whole m k))) ∘ arrange (hotKey o (GraphIndex (Whole m k) (Coordinates (2*N) (Whole m k))) (2*N))
def pureHeight := paceDepth (GraphIndex (Whole m k) (Coordinates (2*N) (Whole m k))) (2*N) top H ∘ arrange (pureKey (GraphIndex (Whole m k) (Coordinates (2*N) (Whole m k))) (2*N) o)
def hotGain := D5.gain (Matrix.of (hotRows f (graphRows R z A hi))) (baseSizes E (Coordinates (2*N) (Whole m k)) b) (hotKey o (GraphIndex (Whole m k) (Coordinates (2*N) (Whole m k))) (2*N)) B
def pureGain := D5.gain (pureMatrix (graphRows R z A hi)) (baseSizes E (Coordinates (2*N) (Whole m k)) b) (pureKey (GraphIndex (Whole m k) (Coordinates (2*N) (Whole m k))) (2*N) o) B

set_option maxHeartbeats 1200000 in
include ho in
theorem main_difference (hx : 1 ≤ (X:ℝ))
    (p : FeeIndex (GraphIndex (Whole m k) (Coordinates (2*N) (Whole m k))) (2*N) (Whole m k) → ℝ)
    (hp : Deductions o (budgetB (Module.finrank ℚ E) (2*N) (Trace.profile X)
        (fun i => packet hζ 1 t (U i))) p) :
    mainBill (hotHeight (N:=N) f o top H) (hotGain f b R z A hi o B) 0 -
      mainBill (pureHeight (N:=N) o top H) (pureGain b R z A hi o B) p =
      localBill b R z A hi o f + panelMass (t:=t) N X U top := by
  have hw : (∑ i, panelDepth top H (2*N) f (GraphIndex (Whole m k) (Coordinates (2*N) (Whole m k))) i) =
      ∑ i, paceDepth (GraphIndex (Whole m k) (Coordinates (2*N) (Whole m k))) (2*N) top H i := by
    simp only [Fintype.sum_sum_type,panelDepth,paceDepth,Sum.elim_inl,Sum.elim_inr,part,
      weighted_sum_top,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  have h₀ : ∀ σ, Tracks (panelMatrix f b R z A hi σ) (hotKey o (GraphIndex (Whole m k) (Coordinates (2*N) (Whole m k))) (2*N)) (hotRates f b R z A hi o σ) := by
    unfold panelMatrix hotRates
    apply tracks_feeRow
    · exact fun _ _ => Real.exp_pos _
    convert hot_det f (graphRows R z A hi) using 1 <;> congr! 4
  have h₁ : ∀ σ, Tracks (standardMatrix b R z A hi σ) (pureKey (GraphIndex (Whole m k) (Coordinates (2*N) (Whole m k))) (2*N) o) (pureRates b R z A hi o σ) := by
    unfold standardMatrix pureRates
    apply tracks_feeRow
    · exact fun _ _ => Real.exp_pos _
    convert pure_det (graphRows R z A hi) using 1 <;> congr! 4
  have h := fee_change f b R z A hi o ho _ _ h₀ h₁ top H 0
  simp only [feeAt,add_zero,hotRates,pureRates] at h
  unfold hotHeight hotGain pureHeight pureGain
  rw [main_fee,main_fee,Deductions.pay o hp ho,panel_budget (t:=t) (N:=N) hζ U top hx,hw]
  simp only [Pi.zero_apply,mul_zero,sum_const_zero,sub_zero]
  linear_combination h

end
end Erdos137.Price.D5
#print axioms Erdos137.Price.D5.main_difference