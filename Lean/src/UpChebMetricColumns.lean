import UpChebMetricExtend
import UpPolarProgramPure

namespace Erdos137.Price.D5
open NumberField Finset Matrix Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Polar
open Module Clear
open scoped Classical
noncomputable section
variable {n : ℕ} {E T : Type} [Field E] [NumberField E] [Fintype T] [DecidableEq T]
set_option linter.unusedSectionVars false
variable (π : Equiv.Perm (Fin n)) (M : Matrix (Fin n) (Fin n) (𝓞 E))

def colMap (E : Type) [Field E] : (Fin n → E) →ₗ[E] (Fin n → E) where
  toFun x := x ∘ π
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem col_inj : Function.Injective (colMap π E) := by
  intro x y h
  exact funext fun i => by simpa [colMap] using congrFun h (π.symm i)

theorem col_span (S : Set (Fin n → 𝓞 E)) :
    (fieldSpan S).map (colMap π E) = fieldSpan ((fun x => x ∘ π) '' S) := by
  rw [fieldSpan,fieldSpan,Submodule.map_span,Set.image_image,Set.image_image]
  rfl

theorem col_selectors (q : Fin n → ℕ) (k : ℕ) :
    (fun x => x ∘ π) '' selectors E q k = selectors E (q ∘ π) k := by
  have he (i : Fin n) : (Pi.single i (1:𝓞 E)) ∘ π = Pi.single (π.symm i) 1 := by
    funext j
    simp [Pi.single_apply,Equiv.eq_symm_apply]
  ext x
  constructor
  · rintro ⟨_,⟨i,rfl⟩,rfl⟩
    exact ⟨⟨π.symm i.val,by simpa using i.property⟩,(he i.val).symm⟩
  rintro ⟨i,rfl⟩
  refine ⟨_,⟨⟨π i.val,i.property⟩,rfl⟩,?_⟩
  simpa only [Equiv.symm_apply_apply] using he (π i.val)

theorem col_dim (q : Fin n → ℕ) (k l : ℕ) :
    finrank E (↥(fieldSpan (selectors E (q ∘ π) k) ⊓
      fieldSpan (initial (M.submatrix id π) l))) =
    finrank E (↥(fieldSpan (selectors E q k) ⊓ fieldSpan (initial M l))) := by
  have hi : initial (M.submatrix id π) l = (fun x => x ∘ π) '' initial M l := by
    ext x
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨M i,⟨i,hi,rfl⟩,rfl⟩
    rintro ⟨_,⟨i,hi,rfl⟩,rfl⟩
    exact ⟨i,hi,rfl⟩
  rw [← col_selectors,hi,← col_span,← col_span,← Submodule.map_inf (colMap π E) (col_inj π)]
  exact (Submodule.equivMapOfInjective _ (col_inj π) _).finrank_eq.symm

theorem col_pivot (q : Fin n → ℕ) (N : ℕ) (i : Fin n) :
    pivotSum (M.submatrix id π) (selectors E (q ∘ π)) N i =
      pivotSum M (selectors E q) N i := by
  simp only [pivotSum,col_dim]

theorem col_gamma (σ : E →+* ℂ) (s : Fin n → ℝ) (i : Fin n) :
    rowGamma (M.submatrix id π) σ (s ∘ π) i = rowGamma M σ s i := by
  have he (l : ℕ) :
      Reverse.front (Cold.squareRows (M.submatrix id π) (Equiv.refl _) σ (s ∘ π)) l =
      (Reverse.front (Cold.squareRows M (Equiv.refl _) σ s) l).submatrix (Equiv.refl _) π := by
    ext i j
    simp [Reverse.front,Cold.squareRows,mul_diagonal,Cold.overC]
  simp only [rowGamma,he,norm_sub]

variable (e e₀ e₁ : Fin n ≃ T)

def columns : Equiv.Perm (Fin (n+n)) :=
  finSumFinEquiv.symm.trans
    ((Equiv.sumCongr (e₀.trans e.symm) (e₁.trans e.symm)).trans finSumFinEquiv)

def placed (a : Bool) (L : Matrix T T (𝓞 E)) :=
  (couple a (L.submatrix e e)).submatrix id (columns e e₀ e₁)

def joinLetters {S : Type} (x z : T → S) :=
  Sum.elim (x ∘ e₀) (z ∘ e₁) ∘ (finSumFinEquiv (m:=n) (n:=n)).symm

theorem transport_col {S : Type} [Zero S] (q : T → S) :
    transport e q ∘ columns e e₀ e₁ = transport e₀ q := by
  funext i
  obtain ⟨j,rfl⟩ := (finSumFinEquiv (m:=n) (n:=n)).surjective i
  simp only [Function.comp_apply,columns,transport,Equiv.trans_apply,Equiv.symm_apply_apply]
  cases j <;> simp

theorem size_col (s : T → ℝ) (δ : ℝ) :
    jointSizes (s ∘ e) δ ∘ columns e e₀ e₁ = jointSizes (s ∘ e₀) δ := by
  funext i
  obtain ⟨j,rfl⟩ := (finSumFinEquiv (m:=n) (n:=n)).surjective i
  simp only [Function.comp_apply,columns,jointSizes,Equiv.trans_apply,Equiv.symm_apply_apply]
  cases j <;> simp

theorem placed_gamma (a : Bool) (L : Matrix T T (𝓞 E)) (σ : E →+* ℂ)
    (s : T → ℝ) (δ : ℝ) (i : Fin (n+n)) :
    rowGamma (placed e e₀ e₁ a L) σ (jointSizes (s ∘ e₀) δ) i =
    rowGamma (couple a (L.submatrix e e)) σ (jointSizes (s ∘ e) δ) i := by
  rw [placed,← size_col e e₀ e₁,col_gamma]

theorem placed_pivot (a : Bool) (L : Matrix T T (𝓞 E))
    (q : T → ℕ) (N : ℕ) (i : Fin (n+n)) :
    pivotSum (placed e e₀ e₁ a L) (selectors E (transport e₀ q)) N i =
    pivotSum (couple a (L.submatrix e e)) (selectors E (transport e q)) N i := by
  rw [placed,← transport_col e e₀ e₁,col_pivot]

theorem placed_unit (a : Bool) (L : Matrix T T (𝓞 E)) (hl : L.det = 1) :
    IsUnit (placed e e₀ e₁ a L) := by
  have hd : IsUnit (couple a (L.submatrix e e)) := by
    rw [Matrix.isUnit_iff_isUnit_det,couple_det,det_submatrix_equiv_self,hl]
    exact isUnit_one
  rw [placed]
  exact (Matrix.isUnit_submatrix_equiv (Equiv.refl _) (columns e e₀ e₁)).mpr hd

theorem join_col {S : Type} (x z : T → S) :
    joinLetters e₀ e₁ x z = joinLetters e e x z ∘ columns e e₀ e₁ := by
  funext i
  obtain ⟨j,rfl⟩ := (finSumFinEquiv (m:=n) (n:=n)).surjective i
  simp only [Function.comp_apply,columns,joinLetters,Equiv.trans_apply,Equiv.symm_apply_apply]
  cases j <;> simp

theorem placed_row (a : Bool) (L : Matrix T T (𝓞 E)) (x z : T → 𝓞 E)
    (i : Fin (n+n)) :
    (∑ j, placed e e₀ e₁ a L i j * joinLetters e₀ e₁ x z j) =
    (∑ j, couple a (L.submatrix e e) i j * joinLetters e e x z j) := by
  rw [join_col e e₀ e₁]
  exact Equiv.sum_comp (columns e e₀ e₁) (fun j => couple a (L.submatrix e e) i j * joinLetters e e x z j)

theorem row_front (a : Bool) (L : Matrix T T (𝓞 E)) (x z : T → 𝓞 E) (i : Fin n) :
    (∑ j, placed e e₀ e₁ a L (i.castAdd n) j * joinLetters e₀ e₁ x z j) =
      ∑ j, L (e i) j * (if a then x j + z j else x j) := by
  rw [placed_row,← Equiv.sum_comp (finSumFinEquiv (m:=n) (n:=n)), Fintype.sum_sum_type]
  symm
  rw [← Equiv.sum_comp e]
  cases a <;> simp [couple,joinLetters,mul_add,sum_add_distrib]

theorem row_rear (a : Bool) (L : Matrix T T (𝓞 E)) (x z : T → 𝓞 E) (i : Fin n) :
    (∑ j, placed e e₀ e₁ a L (Fin.natAdd n i) j * joinLetters e₀ e₁ x z j) = z (e i) := by
  rw [placed_row,← Equiv.sum_comp (finSumFinEquiv (m:=n) (n:=n)), Fintype.sum_sum_type]
  simp [couple,joinLetters,Matrix.one_apply]

end
end Erdos137.Price.D5
#print axioms Erdos137.Price.D5.placed_gamma
#print axioms Erdos137.Price.D5.placed_pivot
#print axioms Erdos137.Price.D5.placed_unit
#print axioms Erdos137.Price.D5.row_front
#print axioms Erdos137.Price.D5.row_rear

namespace Erdos137.Price.D5
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus
open Erdos137.Calibration NumberField Finset
open scoped Classical
noncomputable section
variable {E X Y Z T I : Type} [Field E] [NumberField E]
  [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] [Finite Z] [Nonempty Z]
  [Fintype T] [DecidableEq T] [Fintype I] {n : ℕ}
  {A : Env X} {B : Env Y} {C : Env Z}
  (P : RowProgram E (A.prod B) C (n+n) I)
  {c : I → Cut} {x : I → X → T → 𝓞 E} {z : I → Y → T → 𝓞 E}
  (hx : ∀ i, A.Typed (c i).I (x i)) (hz : ∀ i, B.Typed (c i).I (z i))
  (e e₀ e₁ : Fin n ≃ T)
  (a : Bool) (L : Matrix T T (𝓞 E)) (h : T → ℝ) (d : I → ℝ)
  (S : Test E A) (U : Test E B)
set_option linter.unusedSectionVars false

structure Aligned (P : RowProgram E (A.prod B) C (n+n) I)
    (e e₀ e₁ : Fin n ≃ T) (a : Bool) (L : Matrix T T (𝓞 E)) (d : I → ℝ)
    (c : I → Cut) (x : I → X → T → 𝓞 E) (z : I → Y → T → 𝓞 E) : Prop where
  hc : P.c = c
  hd : P.d = d
  matrix : P.M = placed e e₀ e₁ a L
  eval : ∀ i v y, P.Φ i v y = ∑ j, v j * joinLetters e₀ e₁ (x i y.1) (z i y.2) j

variable {P e e₀ e₁ a L d}
theorem Aligned.expand (p : Aligned P e e₀ e₁ a L d c x z) (h : T → ℝ) :
    ∀ i j y, P.Φ i (P.M (Fin.castAdd n j)) y =
      ∑ k, L (e j) k * (if a then x i y.1 k + z i y.2 k else x i y.1 k) := by
  intro i j y
  rw [p.eval,p.matrix,row_front]

theorem pull_tap {f : Y → X} (hf : B.Local A f) (t : Tap E A) (r : ℝ) :
    (Test.tap t r).pull hf = Test.tap (t.pull hf) r := Test.pull_run hf _ _

def frontTaps (i : I) :=
  ∑ j : Fin n, Test.tap (K:=E)
    ⟨P.c i,P.Φ i (P.M (j.castAdd n)),(P.active i _).mono (P.c i).le,0⟩
    (P.d i + transport e h (j.castAdd n))

def rearTaps (i : I) :=
  ∑ j : Fin n, Test.tap (K:=E)
    ⟨P.c i,P.Φ i (P.M (Fin.natAdd n j)),(P.active i _).mono (P.c i).le,0⟩
    (P.d i + transport e h (Fin.natAdd n j))

theorem Aligned.rear (p : Aligned P e e₀ e₁ a L d c x z) (i : I) :
    rearTaps (P:=P) (e:=e) h i =
    (stamp (hz i) (d i) 0).pull (Env.local_snd (A:=A)) := by
  rw [rearTaps,stamp,map_sum,← Equiv.sum_comp e]
  refine sum_congr rfl fun j _ => ?_
  rw [pull_tap]
  refine congrArg₂ Test.tap (Tap.ext (congrFun p.hc i) (funext fun y => ?_) rfl) ?_
  · exact (p.eval i _ y).trans (by rw [p.matrix,row_rear]; rfl)
  simp [p.hd,transport]

theorem Aligned.hot (p : Aligned P e e₀ e₁ true L d c x z) (i : I) :
    frontTaps (P:=P) (e:=e) h i =
    rowsTest (addTyped (hx i) (hz i)) L (fun j => d i + h j) := by
  unfold frontTaps rowsTest
  rw [← Equiv.sum_comp e]
  refine sum_congr rfl fun j _ => ?_
  refine congrArg₂ Test.tap (Tap.ext (congrFun p.hc i) (funext fun y => ?_) rfl) ?_
  · exact p.expand h i j y
  simp [p.hd,transport]

theorem Aligned.plain (p : Aligned P e e₀ e₁ false L d c x z) (i : I) :
    frontTaps (P:=P) (e:=e) h i =
    (rowsTest (hx i) L (fun j => d i + h j)).pull (Env.local_fst (B:=B)) := by
  unfold frontTaps rowsTest
  rw [map_sum,← Equiv.sum_comp e]
  refine sum_congr rfl fun j _ => ?_
  rw [pull_tap]
  refine congrArg₂ Test.tap (Tap.ext (congrFun p.hc i) (funext fun y => ?_) rfl) ?_
  · exact p.expand h i j y
  simp [p.hd,transport]

theorem x_split :
    P.xTest (pairedTest S U) (transport e h) = pairedTest S U +
      ((∑ i, frontTaps (P:=P) (e:=e) h i) + ∑ i, rearTaps (P:=P) (e:=e) h i) := by
  simp only [RowProgram.xTest,rowTest,Fin.sum_univ_add,sum_add_distrib,frontTaps,rearTaps]

theorem Aligned.hot_test (p : Aligned P e e₀ e₁ true L d c x z) :
    P.xTest (pairedTest S U) (transport e h) =
      mixed hx hz L (fun i j => d i + h j) S (U + basal hz d) := by
  rw [x_split]
  simp only [p.hot hx hz h,p.rear hz h,pairedTest,mixed,map_add,basal,map_sum]
  ac_rfl

theorem Aligned.plain_test (p : Aligned P e e₀ e₁ false L d c x z) :
    P.xTest (pairedTest S U) (transport e h) =
      pairedTest (alone hx L (fun i j => d i + h j) S) (U + basal hz d) := by
  rw [x_split]
  simp only [p.plain hx h,p.rear hz h,pairedTest,alone,map_add,basal,map_sum]
  ac_rfl

theorem reserve_absorb [Profiles] (W : WindowPrice.System E) (H : ℝ) (s : ℕ) :
    W.C.cost (U + footing hz d H s + basal hz d) =
    W.C.cost (U + footing hz d H s) := by
  refine W.C_transfer.cost_congr fun M => ?_
  rw [Test.read_add,sup_eq_left]
  rw [Test.read_add,footing,Test.read_add]
  exact le_sup_of_le_right le_sup_left

theorem mix_absorb [Profiles] (W : WindowPrice.System E) (H : ℝ) (s : ℕ) :
    W.C.cost (mixed hx hz L (fun i j => d i + h j) S (U + footing hz d H s + basal hz d)) =
    W.C.cost (mixed hx hz L (fun i j => d i + h j) S (U + footing hz d H s)) := by
  refine W.C_transfer.cost_congr fun M => ?_
  have he : (U + footing hz d H s + basal hz d).read M =
      (U + footing hz d H s).read M := by
    rw [Test.read_add,sup_eq_left]
    rw [Test.read_add,footing,Test.read_add]
    exact le_sup_of_le_right le_sup_left
  simp only [mixed,Test.read_add,Test.read_pull,he]

end
end Erdos137.Price.D5
#print axioms Erdos137.Price.D5.Aligned.hot_test
#print axioms Erdos137.Price.D5.Aligned.plain_test
#print axioms Erdos137.Price.D5.mix_absorb

namespace Erdos137.Price.D5
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus
open Erdos137.Calibration NumberField Finset
open scoped Classical
noncomputable section
variable {E X Y Z T I : Type} [Field E] [NumberField E]
  [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] [Finite Z] [Nonempty Z]
  [Fintype T] [DecidableEq T] [Fintype I] {n : ℕ}
  {A : Env X} {B : Env Y} {C : Env Z}
  {c : I → Cut} {x : I → X → T → 𝓞 E} {z : I → Y → T → 𝓞 E}
  (hx : ∀ i, A.Typed (c i).J (x i)) (hz : ∀ i, B.Typed (c i).J (z i))
  (e e₀ e₁ : Fin n ≃ T)
  (a : Bool) (L : Matrix T T (𝓞 E)) (d : I → ℝ)
  (r : ℕ → ℝ) (Q : Matrix (Fin (n+n)) (Fin (n+n)) (𝓞 E))
  (Ψ : I → (Fin (n+n) → 𝓞 E) →ₗ[𝓞 E] (Z → 𝓞 E))
  (hΨ : ∀ i v, C.Typed (c i).J (Ψ i v))
set_option linter.unusedSectionVars false

def joinForm (x : X → T → 𝓞 E) (z : Y → T → 𝓞 E) :
    (Fin (n+n) → 𝓞 E) →ₗ[𝓞 E] (X × Y → 𝓞 E) where
  toFun v y := ∑ j, v j * joinLetters e₀ e₁ (x y.1) (z y.2) j
  map_add' v w := by funext y; simp [add_mul,sum_add_distrib]
  map_smul' u v := by funext y; simp [mul_sum,mul_assoc]

include hx hz in
theorem join_typed (i : I) (v : Fin (n+n) → 𝓞 E) :
    (A.prod B).Typed (c i).J (joinForm e₀ e₁ (x i) (z i) v) := by
  intro y y' hy
  exact congrArg₂ (fun b c => ∑ j, v j * joinLetters e₀ e₁ b c j)
    (hx i hy.1) (hz i hy.2)

def assembleProgram : RowProgram E (A.prod B) C (n+n) I where
  c := c
  d := d
  r := r
  M := placed e e₀ e₁ a L
  Q := Q
  Φ i := joinForm e₀ e₁ (x i) (z i)
  Ψ := Ψ
  active := join_typed hx hz e₀ e₁
  spare := hΨ

theorem assemble_aligned :
    Aligned (assembleProgram hx hz e e₀ e₁ a L d r Q Ψ hΨ) e e₀ e₁ a L d c x z :=
  ⟨rfl,rfl,rfl,fun _ _ _ => rfl⟩

end
end Erdos137.Price.D5
#print axioms Erdos137.Price.D5.assemble_aligned
