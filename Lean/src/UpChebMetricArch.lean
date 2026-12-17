import PricePanelMass
import UpChebMetricCompare
import UpChebMetricBlocks
namespace Erdos137.Price.D5
open NumberField Finset Matrix Erdos137.Relative Erdos137.Up
open Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Polar
open OAI.NumberTheory.Transcendence.Arith Erdos364.Relative
open scoped Classical
noncomputable section
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra F E]
  {T : Type} [Fintype T] [DecidableEq T]
  (M : Matrix T T (𝓞 E)) (σ : E →+* ℂ) (s : T → ℝ) (key : T → ℕ)
set_option linter.unusedSectionVars false

theorem scale_tracks (hs : ∀ i, 0 < s i) (hm : M.det = 1)
    (W : ℝ) (ν : Fin (Fintype.card T) → ℝ)
    (h : ∀ l, logNorm (Reverse.front
      (Cold.squareRows (M.submatrix (arrange key) id) (arrange key) σ
        (fun i => Real.exp W * s i)) l) =
      ∑ i : Reverse.Before (Fintype.card T) l, Real.log (ν i.val)) :
    Tracks (matrixAt M σ s) key (fun i => Real.log (ν ((arrange key).symm i)) - W) := by
  let e := arrange key
  let B := M.submatrix e id
  have hd : (B.submatrix id e).det ≠ 0 := by
    change (M.submatrix e e).det ≠ 0
    rw [det_submatrix_equiv_self,hm]; exact one_ne_zero
  have he : Cold.squareRows B e σ (fun i => Real.exp W * s i) =
      (Real.exp W:ℂ) • Cold.squareRows B e σ s := by
    ext i j
    simp only [Cold.squareRows,Matrix.smul_apply,mul_diagonal,smul_eq_mul,Complex.ofReal_mul]
    ring
  obtain ⟨ρ,h₀,h₁⟩ := front_shift _ (Cold.square_ne B e σ s hs hd) W
  refine tracks_of_front _ _ (fun i => Real.log (ν i) - W) ?_
  intro l
  change logNorm (Reverse.front ((matrixAt M σ s).submatrix e e) l) =
    ∑ i : Reverse.Before (Fintype.card T) l, (Real.log (ν i.val) - W)
  have hh := h l
  rw [matrixAt_eq,h₀,sum_sub_distrib,← hh,he,h₁,sum_add_distrib,add_sub_cancel_right]

theorem tracks_exist (hs : ∀ i, 0 < s i) (hm : M.det = 1) :
    ∃ ν, Tracks (matrixAt M σ s) key ν := by
  let e := arrange key
  let B := M.submatrix e id
  have hd : (B.submatrix id e).det ≠ 0 := by
    change (M.submatrix e e).det ≠ 0
    rw [det_submatrix_equiv_self,hm]; exact one_ne_zero
  obtain ⟨ρ,h₀,_⟩ := front_shift _ (Cold.square_ne B e σ s hs hd) 0
  refine ⟨_,tracks_of_front _ _ ρ ?_⟩
  rw [matrixAt_eq]
  exact h₀
end
end Erdos137.Price.D5
#print axioms Erdos137.Price.D5.scale_tracks

namespace Erdos137.Price.D5
open NumberField Finset Matrix Erdos137.Relative Erdos137.Up
open Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Polar
open OAI.NumberTheory.Transcendence.Arith Erdos364.Relative
open scoped Classical
noncomputable section
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra F E]
  {α : Type} [Fintype α] {m : α → ℕ} {k n : ℕ} (f : Flag F)
set_option linter.unusedSectionVars false
variable (b : (Whole m k) → ℝ) (R : (Whole m k) → (Coordinates n (Whole m k)) → E) (z : (Whole m k) → ℕ)
  (A : (Coordinates n (Whole m k)) → (Coordinates n (Whole m k)) → 𝓞 E)
  (hi : ∀ (i : Whole m k) (j : (Coordinates n (Whole m k))), IsIntegral ℤ ((z i:E)*R i j)) (o : Option (Whole m k) → ℕ)

def standardMatrix (σ : E →+* ℂ) :=
  matrixAt (pureMatrix (graphRows R z A hi)) σ (baseSizes E (Coordinates n (Whole m k)) b σ)

variable (ho : Function.Injective o) (ν μ : (E →+* ℂ) → ((GraphIndex (Whole m k) (Coordinates n (Whole m k))) ⊕ (Coordinates n (Whole m k))) → ℝ)
  (hv : ∀ σ, Tracks (panelMatrix f b R z A hi σ) (hotKey o (GraphIndex (Whole m k) (Coordinates n (Whole m k))) n) (ν σ))
  (hm : ∀ σ, Tracks (standardMatrix b R z A hi σ) (pureKey (GraphIndex (Whole m k) (Coordinates n (Whole m k))) n o) (μ σ))

include ho hv in
theorem conjugate (σ : E →+* ℂ) (i : Fin (n+1)) :
    ν (star σ) (.inr (.inl i)) = ν σ (.inr (.inl i)) := by
  let a := start n (o none) + (n-i.val)
  have eq (x : ((GraphIndex (Whole m k) (Coordinates n (Whole m k))) ⊕ (Coordinates n (Whole m k)))) : (a ≤ (hotKey o (GraphIndex (Whole m k) (Coordinates n (Whole m k))) n) x ∧ (hotKey o (GraphIndex (Whole m k) (Coordinates n (Whole m k))) n) x < a+1) ↔ x = .inr (.inl i) := by
    rw [← hot_row o ho x i]; unfold a; omega
  have e := tracked_sum (hv (star σ)) a (a+1) (Nat.le_succ _)
  have h := tracked_sum (hv σ) a (a+1) (Nat.le_succ _)
  simp only [eq,sum_ite_eq',mem_univ,ite_true] at e h
  have ha : panelMatrix f b R z A hi (star σ) =
      (panelMatrix f b R z A hi σ).map (starRingEnd ℂ) := matrixAt_star _ σ _
  rw [e,h,ha,firstLog_star,firstLog_star]

theorem embeddings (g : (E →+* ℂ) → ℝ) (hg : ∀ σ, g (star σ) = g σ) :
    (∑ σ, g σ) = ∑ w : InfinitePlace E, (w.mult:ℝ) * g w.embedding := by
  have h (v : InfinitePlace E) (σ : E →+* ℂ) (he : InfinitePlace.mk σ = v) :
      g σ = g v.embedding := by
    subst v
    rcases InfinitePlace.embedding_mk_eq σ with he|he
    · rw [he]
    exact (hg σ).symm.trans (congrArg g he.symm)
  rw [← univ.sum_fiberwise (fun σ : E →+* ℂ => InfinitePlace.mk σ)]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_congr rfl (fun σ hσ => h v σ (mem_filter.mp hσ).2),
    sum_const,InfinitePlace.card_filter_mk_eq,nsmul_eq_mul]

include ho hv hm in
theorem fee_change (top : Option (Whole m k) → ℝ) (H c : ℝ) :
    (∑ σ, feeAt (panelDepth top H n f (GraphIndex (Whole m k) (Coordinates n (Whole m k)))) (ν σ) c) -
      (∑ σ, feeAt (paceDepth (GraphIndex (Whole m k) (Coordinates n (Whole m k))) n top H) (μ σ) c) = localBill b R z A hi o f := by
  have h (σ : E →+* ℂ) : feeAt (paceDepth (GraphIndex (Whole m k) (Coordinates n (Whole m k))) n top H) (ν σ) c =
      feeAt (paceDepth (GraphIndex (Whole m k) (Coordinates n (Whole m k))) n top H) (μ σ) c :=
    price_same (γ:=GraphIndex (Whole m k) (Coordinates n (Whole m k))) (J:=Whole m k)
      (n:=n) o ho top H _ _ _ _ (hv σ) (hm σ)
      (fun l => by
        unfold panelMatrix standardMatrix
        convert block_change (γ:=GraphIndex (Whole m k) (Coordinates n (Whole m k)))
          (m:=m) (k:=k) (n:=n) f (graphRows R z A hi) o σ (baseSizes E (Coordinates n (Whole m k)) b σ) l using 1 <;> congr! 6 <;> subsingleton) c
  rw [← sum_sub_distrib]
  simp_rw [← h,flag_difference]
  rw [← mul_sum,localBill,weightedLengths]
  refine congrArg (f.w * ·) ?_
  let g (σ : E →+* ℂ) := ∑ i : Fin (n+1), centered n i.val * ν σ (.inr (.inl i))
  have hg (σ) : g (star σ) = g σ :=
    sum_congr rfl fun i _ => congrArg (centered n i.val * ·)
      (conjugate f b R z A hi o ho ν hv σ i)
  refine (embeddings g hg).trans ?_
  exact sum_congr rfl fun w _ => congrArg ((w.mult:ℝ) * ·)
    (sum_congr rfl fun i _ => congrArg (centered n i.val * ·)
      (row_length f b R z A hi o ho w (ν w.embedding) (hv w.embedding) i))

end
end Erdos137.Price.D5
#print axioms Erdos137.Price.D5.fee_change

namespace Erdos137.Price.D5
open NumberField Finset Matrix Erdos137.Relative Erdos137.Up
open Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Polar
open OAI.NumberTheory.Transcendence.Arith Erdos364.Relative
open scoped Classical
noncomputable section
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra F E]
  {α : Type} [Fintype α] {m : α → ℕ} {k n : ℕ} (f : Flag F)
set_option linter.unusedSectionVars false
variable (b : (Whole m k) → ℝ) (R : (Whole m k) → (Coordinates n (Whole m k)) → E) (z : (Whole m k) → ℕ)
  (A : (Coordinates n (Whole m k)) → (Coordinates n (Whole m k)) → 𝓞 E)
  (hi : ∀ (i : Whole m k) (j : (Coordinates n (Whole m k))), IsIntegral ℤ ((z i:E)*R i j)) (o : Option (Whole m k) → ℕ)
variable [IsTotallyComplex E] {u : E} (hu : u^2=3)
  (a : ℕ) (j : FinitePlace E → Fin 12)
  (ho : Function.Injective o) (μ : (E →+* ℂ) → ((GraphIndex (Whole m k) (Coordinates n (Whole m k))) ⊕ (Coordinates n (Whole m k))) → ℝ)
  (hm : ∀ σ, Tracks (standardMatrix b R z A hi σ) (pureKey (GraphIndex (Whole m k) (Coordinates n (Whole m k))) n o) (μ σ))

include ho hm in
theorem standard_step (x : Option (Whole m k)) (σ : E →+* ℂ) (c : ℝ) :
    (∑ i, if (pureKey (GraphIndex (Whole m k) (Coordinates n (Whole m k))) n o) i = o x+1 then μ σ i + c else 0) =
      stepLog (graphRows R z A hi) o (baseSizes E (Coordinates n (Whole m k)) b) x σ + blockSize n x * c := by
  have he := tracked_sum (hm σ) (o x+1) (o x+1+1) (Nat.le_succ _)
  have eq (i : ((GraphIndex (Whole m k) (Coordinates n (Whole m k))) ⊕ (Coordinates n (Whole m k)))) : (o x+1 ≤ (pureKey (GraphIndex (Whole m k) (Coordinates n (Whole m k))) n o) i ∧ (pureKey (GraphIndex (Whole m k) (Coordinates n (Whole m k))) n o) i < o x+1+1) ↔ (pureKey (GraphIndex (Whole m k) (Coordinates n (Whole m k))) n o) i = o x+1 := by omega
  simp only [eq] at he
  have hc := block_count (GraphIndex (Whole m k) (Coordinates n (Whole m k))) n o ho x c
  dsimp only at hc
  rw [Equiv.sum_comp (arrange (pureKey (GraphIndex (Whole m k) (Coordinates n (Whole m k))) n o)) (fun i => if (pureKey (GraphIndex (Whole m k) (Coordinates n (Whole m k))) n o) i = o x+1 then c else 0)] at hc
  have hf (l : ℕ) : firstLog (standardMatrix b R z A hi σ) (pureKey (GraphIndex (Whole m k) (Coordinates n (Whole m k))) n o) (l+1) =
      Polar.prefixLog (graphRows R z A hi) o (baseSizes E (Coordinates n (Whole m k)) b) σ (blockDepth (GraphIndex (Whole m k) (Coordinates n (Whole m k))) n o l) := by
    rw [firstLog,standardMatrix,matrixAt_eq]
    rfl
  rw [hf,hf] at he
  rw [stepLog,← he,← hc,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by split <;> simp

def commonFee (H c : ℝ) (μ : (E →+* ℂ) → ((GraphIndex (Whole m k) (Coordinates n (Whole m k))) ⊕ (Coordinates n (Whole m k))) → ℝ) :=
  H * (∑ σ, ∑ i, (μ σ (.inl i) + c))

include ho hm in
theorem standard_fee (T : Scalar.Profile) (p : (Whole m k) → Scalar.Profile)
    (top : Option (Whole m k) → ℝ) (H c : ℝ) :
    let e := (Module.finrank ℚ E:ℝ)
    let s := (scheduled hu a j n o).scale (fun w => rawGraph w b R z A) z 1
    (∑ σ, feeAt (paceDepth (GraphIndex (Whole m k) (Coordinates n (Whole m k))) n top H) (μ σ) c) - commonFee H c μ =
      predict n e T p s c top + ∑ x, top x * budgetB e n T p x := by
  intro e s
  have h (σ : E →+* ℂ) := pace_sum o ho top H (fun i => μ σ i + c)
  unfold feeAt commonFee
  simp_rw [h,standard_step b R z A hi o ho μ hm]
  rw [sum_add_distrib,← mul_sum,add_sub_cancel_left,sum_comm,
    ← measured_pred hu a j n o b R z A hi T p (B:=budgetB e n T p) rfl,
    purePred,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  have hx := step_all b R z A hi o hu a j ho x 0 c
  have hs : fullSize E (Coordinates n (Whole m k)) b 0 = baseSizes E (Coordinates n (Whole m k)) b := by
    funext σ i
    rw [fullSize,Real.exp_zero,one_mul]
  rw [hs,zero_add] at hx
  rw [← mul_sum,hx]
  unfold e
  ring
end
end Erdos137.Price.D5
#print axioms Erdos137.Price.D5.standard_fee
