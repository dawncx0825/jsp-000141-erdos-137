import UpChebPriceFrame
import UpPolarSimplex
import UpChebMetricMinimum
import UpChebMetricPrediction
namespace Erdos137.Price.D5
open NumberField Finset Matrix Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Polar
open Module Clear
open scoped Classical
noncomputable section
variable {n : ℕ} {E T : Type} [Field E] [NumberField E] [Fintype T] [DecidableEq T]
set_option linter.unusedSectionVars false
variable (e : Fin n ≃ T)

def transport {S : Type} [Zero S] (v : T → S) : Fin (n+n) → S :=
  Sum.elim (v ∘ e) (fun _ => 0) ∘ (finSumFinEquiv (m:=n) (n:=n)).symm

def transportMap (E : Type) [Field E] : (T → E) →ₗ[E] (Fin (n+n) → E) where
  toFun := transport e
  map_add' x y := by
    funext i
    obtain ⟨j,rfl⟩ := (finSumFinEquiv (m:=n) (n:=n)).surjective i
    cases j <;> simp [transport]
  map_smul' a x := by
    funext i
    obtain ⟨j,rfl⟩ := (finSumFinEquiv (m:=n) (n:=n)).surjective i
    cases j <;> simp [transport]

theorem transport_inj : Function.Injective (transportMap e E) := by
  intro v w h
  funext i
  obtain ⟨j,rfl⟩ := e.surjective i
  simpa [transportMap,transport] using congrFun h (j.castAdd n)

theorem transport_span (S : Set (T → 𝓞 E)) :
    (fieldSpan S).map (transportMap e E) = fieldSpan (transport e '' S) := by
  rw [fieldSpan,fieldSpan,Submodule.map_span,Set.image_image,Set.image_image]
  refine congrArg (Submodule.span E) ?_
  refine congrArg (fun f => f '' S) ?_
  funext x i
  obtain ⟨j,rfl⟩ := (finSumFinEquiv (m:=n) (n:=n)).surjective i
  cases j <;> simp [transportMap,transport,liftRows]

theorem transport_selectors (q : T → ℕ) (k : ℕ) :
    transport e '' selectors E q (k+1) = selectors E (transport e q) (k+1) := by
  have he (i : T) :
      transport e (Pi.single i (1:𝓞 E)) = Pi.single ((e.symm i).castAdd n) 1 := by
    obtain ⟨i,rfl⟩ := e.surjective i
    funext j
    obtain ⟨j,rfl⟩ := (finSumFinEquiv (m:=n) (n:=n)).surjective j
    cases j <;> simp [transport,Pi.single_apply]
    intro heq
    have hval := congrArg Fin.val heq
    simp only [Fin.val_addNat,Fin.val_castAdd] at hval
    omega
  ext x
  constructor
  · rintro ⟨_,⟨i,rfl⟩,rfl⟩
    exact ⟨⟨(e.symm i.val).castAdd n,by simpa [transport] using i.property⟩,(he i.val).symm⟩
  rintro ⟨⟨i,h⟩,rfl⟩
  obtain ⟨j,rfl⟩ := (finSumFinEquiv (m:=n) (n:=n)).surjective i
  rcases j with j|j
  · have hj : k+1 ≤ q (e j) := by simpa [transport] using h
    refine ⟨_,⟨⟨e j,hj⟩,rfl⟩,?_⟩
    simpa only [Equiv.symm_apply_apply,finSumFinEquiv_apply_left] using he (e j)
  simp [transport] at h

variable (M : Matrix T T (𝓞 E))
theorem transport_initial (l : ℕ) (hl : l ≤ n) :
    transport e '' initial (fun i => M (e i)) l =
    initial (couple false (M.submatrix e e)) l := by
  have he (i : Fin n) : transport e (M (e i)) =
      couple false (M.submatrix e e) (i.castAdd n) := by
    funext j
    obtain ⟨j,rfl⟩ := (finSumFinEquiv (m:=n) (n:=n)).surjective j
    cases j <;> simp [transport,couple]
  ext x
  constructor
  · rintro ⟨_,⟨i,hi,rfl⟩,rfl⟩
    exact ⟨i.castAdd n,hi,(he i).symm⟩
  rintro ⟨i,hi,rfl⟩
  obtain ⟨j,rfl⟩ := (finSumFinEquiv (m:=n) (n:=n)).surjective i
  rcases j with j|j
  · exact ⟨_,⟨j,hi,rfl⟩,he j⟩
  change n+j.val < l at hi
  omega

theorem transport_dim (q : T → ℕ) (k l : ℕ) (hl : l ≤ n) :
    finrank E (↥(fieldSpan (selectors E (transport e q) (k+1)) ⊓
      fieldSpan (initial (couple false (M.submatrix e e)) l))) =
    finrank E (↥(fieldSpan (selectors E q (k+1)) ⊓
      fieldSpan (initial (fun i => M (e i)) l))) := by
  rw [← transport_selectors,← transport_initial e M l hl,← transport_span,← transport_span,
    ← Submodule.map_inf (transportMap e E) (transport_inj e)]
  exact (Submodule.equivMapOfInjective _ (transport_inj e) _).finrank_eq.symm

theorem pure_pivot (q : T → ℕ) (N : ℕ) (i : Fin n) :
    pivotSum (couple false (M.submatrix e e)) (selectors E (transport e q)) N
      (i.castAdd n) = pivotSum (fun j => M (e j)) (selectors E q) N i := by
  unfold pivotSum
  refine sum_congr rfl fun k _ => ?_
  rw [transport_dim e M q k _ (show (i.castAdd n).val+1 ≤ n from i.isLt),
      transport_dim e M q k _ (show (i.castAdd n).val ≤ n from i.isLt.le)]
  rfl

end
end Erdos137.Price.D5
#print axioms Erdos137.Price.D5.pure_pivot

namespace Erdos137.Price.D5
open NumberField Finset Matrix Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Polar
open Reverse
open scoped Classical
noncomputable section
variable {n : ℕ} {E : Type} [Field E] [NumberField E]
  (M : Matrix (Fin n) (Fin n) (𝓞 E)) (σ : E →+* ℂ) (s : Fin n → ℝ) (δ : ℝ)

def frontEquiv {l : ℕ} (hl : l ≤ n) : Before n l ≃ Before (n+n) l where
  toFun i := ⟨i.val.castAdd n,i.property⟩
  invFun i := ⟨⟨i.val.val,i.property.trans_le hl⟩,i.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem pure_prefix (l : ℕ) (hl : l ≤ n) :
    logNorm (Reverse.front (Cold.squareRows (couple false M) (Equiv.refl _) σ
        (jointSizes s δ)) l) =
      logNorm (Reverse.front (Cold.squareRows M (Equiv.refl _) σ s) l) := by
  let W := Reverse.front (Cold.squareRows M (Equiv.refl _) σ s) l
  let C := Reverse.front (Cold.squareRows (couple false M) (Equiv.refl _) σ (jointSizes s δ)) l
  have he : C.submatrix (frontEquiv hl) (finSumFinEquiv (m:=n) (n:=n)) =
      fromCols W (0 : Matrix (Before n l) (Fin n) ℂ) := by
    ext i (j|j) <;>
      simp [C,W,frontEquiv,Reverse.front,Cold.squareRows,mul_diagonal,Cold.overC,
        couple,jointSizes]
  rw [← norm_sub C (frontEquiv hl) (finSumFinEquiv (m:=n) (n:=n)),he,
    logNorm,conjTranspose_fromCols_eq_fromRows_conjTranspose,fromCols_mul_fromRows]
  simp only [Matrix.zero_mul,add_zero]
  rfl

theorem pure_gamma (i : Fin n) :
    rowGamma (couple false M) σ (jointSizes s δ) (i.castAdd n) = rowGamma M σ s i := by
  simp only [rowGamma]
  rw [pure_prefix M σ s δ _ (show (i.castAdd n).val+1 ≤ n from i.isLt),
    pure_prefix M σ s δ _ (show (i.castAdd n).val ≤ n from i.isLt.le)]
  rfl

end
end Erdos137.Price.D5
#print axioms Erdos137.Price.D5.pure_gamma

namespace Erdos137.Price.D5
open NumberField Finset Matrix Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Polar
open Erdos137.Calibration
open scoped Classical
noncomputable section
variable {n : ℕ} {E : Type} [Field E] [NumberField E]
  (M : Matrix (Fin n) (Fin n) (𝓞 E)) (s : (E →+* ℂ) → Fin n → ℝ) (δ B H : ℝ)
  (h : Fin n → ℝ) (J : Fin (n+n) → ℝ)

def padHeight : Fin (n+n) → ℝ := transport (Equiv.refl _) h

theorem pad_ordered (hH : 0 ≤ H) (hh : h ∈ orderedBox n H) :
    padHeight h ∈ orderedBox (n+n) H := by
  constructor
  · intro i j hi
    obtain ⟨i,rfl⟩ := (finSumFinEquiv (m:=n) (n:=n)).surjective i
    obtain ⟨j,rfl⟩ := (finSumFinEquiv (m:=n) (n:=n)).surjective j
    rw [padHeight,transport]
    simp only [Function.comp_apply,Equiv.symm_apply_apply]
    rcases i with i|i <;> rcases j with j|j
    · exact hh.1 (show i ≤ j from hi)
    · exact (hh.2 i).1
    · change n+i.val ≤ j.val at hi; omega
    exact le_rfl
  intro i
  obtain ⟨i,rfl⟩ := (finSumFinEquiv (m:=n) (n:=n)).surjective i
  rw [padHeight,transport]
  simp only [Function.comp_apply,Equiv.symm_apply_apply]
  cases i
  · exact hh.2 _
  exact ⟨le_rfl,hH⟩

def gainFull (i : Fin n) := B + ∑ σ, rowGamma M σ (s σ) i

def massError (E : Type) [Field E] [NumberField E] (δ H : ℝ) (n : ℕ) :=
  n * (H * ((Module.finrank ℚ E:ℝ) * (Real.log (1+δ^2)/2)))

theorem gain_agree (σ : E →+* ℂ) (i : Fin n) :
    Erdos137.Calibration.gamma (m:=fun _ : Unit => n) (fun _ => M)
      (fun τ _ => s τ) σ () i = rowGamma M σ (s σ) i := rfl

theorem pad_bill (g : Fin (n+n) → ℝ) :
    mainBill (padHeight h) g J =
      mainBill h (fun i => g (i.castAdd n)) (fun i => J (i.castAdd n)) := by
  rw [mainBill,← Equiv.sum_comp (finSumFinEquiv (m:=n) (n:=n)),Fintype.sum_sum_type]
  simp [padHeight,transport,mainBill]

theorem pure_bill :
    mainBill (padHeight h) (gainFull (couple false M) (fun σ => jointSizes (s σ) δ) B) J =
    mainBill h (gainFull M s B) (fun i => J (i.castAdd n)) := by
  rw [pad_bill]
  simp only [gainFull,pure_gamma]
  rfl

theorem mixed_bill (hm : M.det ≠ 0) (hs : ∀ σ i, 1 ≤ s σ i) (hδ : 0 < δ)
    (hh : h ∈ orderedBox n H) (hj : ∀ i : Fin n, J (i.castAdd n) = 0) :
    mainBill (padHeight h) (gainFull (couple true M) (fun σ => jointSizes (s σ) δ) B) J ≤
    mainBill h (gainFull M s B) 0 + massError E δ H n := by
  have he : massError E δ H n =
      ∑ _ : Fin n, H * ((Module.finrank ℚ E:ℝ) * (Real.log (1+δ^2)/2)) := by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,massError]
  rw [pad_bill,mainBill,mainBill,he,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have hg := sum_le_sum (s:=univ) fun σ _ => reserve_upper M σ (s σ) δ true hm (hs σ) hδ i
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,Embeddings.card] at hg
  rw [hj,Pi.zero_apply,sub_zero,sub_zero]
  unfold gainFull
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl hg) (hh.2 i).1).trans ?_
  rw [← add_assoc,mul_add]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (hh.2 i).2
    (mul_nonneg (by positivity) (div_nonneg (Real.log_nonneg (by nlinarith [sq_nonneg δ])) (by norm_num))))
end
end Erdos137.Price.D5
#print axioms Erdos137.Price.D5.pure_bill
#print axioms Erdos137.Price.D5.mixed_bill

namespace Erdos137.Price.D5
open NumberField Finset Matrix Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Polar
open Erdos137.Calibration
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {Λ : Type} [Fintype Λ] [Nonempty Λ]

theorem cold_mean (gap mixed pureC : Λ → ℝ) (panel bill : ℝ)
    (hm hp : Fin n → ℝ) (gm gp : Λ → Fin n → ℝ) (p : Fin n → ℝ)
    (em ep : ℝ)
    (hgap : ∀ l, gap l = mixed l - pureC l - panel)
    (hd : ∀ l, mainBill hm (gm l) 0 - mainBill hp (gp l) p = bill + panel)
    (hmix : (𝔼 l, mixed l) ≤ (𝔼 l, mainBill hm (gm l) 0) + em)
    (hpure : (𝔼 l, mainBill hp (gp l) p) ≤ (𝔼 l, pureC l) + ep) :
    (𝔼 l, gap l) ≤ bill + (em+ep) := by
  have h := congrArg (fun f : Λ → ℝ => 𝔼 l, f l) (funext hd)
  rw [expect_sub_distrib,expect_const univ_nonempty] at h
  simp only [hgap,expect_sub_distrib,expect_const univ_nonempty]
  linarith only [h,hmix,hpure]

theorem reflected_bound (gap mixed pureC : Λ → ℝ) (panel bill : ℝ)
    (hm hp : Fin n → ℝ) (gm gp : Λ → Fin n → ℝ) (p : Fin n → ℝ)
    {m : ℕ} (wm wp : Fin m → ℝ) (Gm Gp Jm Jp : Λ → Fin m → ℝ)
    (ε η : ℝ)
    (hgap : ∀ l, gap l = mixed l - pureC l - panel)
    (hd : ∀ l, mainBill hm (gm l) 0 - mainBill hp (gp l) p = bill + panel)
    (hwm : ∀ l, mainBill wm (Gm l) (Jm l) ≤ mainBill hm (gm l) 0 + η)
    (hwp : ∀ l, mainBill wp (Gp l) (Jp l) = mainBill hp (gp l) p)
    (hmix : |(𝔼 l, mainBill wm (Gm l) (Jm l)) - (𝔼 l, mixed l)| ≤ ε)
    (hpure : |(𝔼 l, mainBill wp (Gp l) (Jp l)) - (𝔼 l, pureC l)| ≤ ε) :
    (𝔼 l, gap l) ≤ bill + (2*ε+η) := by
  rw [show 2*ε+η = (ε+η)+ε by ring]
  apply cold_mean gap mixed pureC panel bill hm hp gm gp p _ _ hgap hd
  · have he := expect_le_expect (s:=univ) (fun l _ => hwm l)
    rw [expect_add_distrib,expect_const univ_nonempty] at he
    linarith only [(abs_le.mp hmix).1,he]
  simp only [hwp] at hpure
  linarith only [(abs_le.mp hpure).2]
end
end Erdos137.Price.D5
#print axioms Erdos137.Price.D5.reflected_bound

namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open NumberField Finset Erdos137.Relative Erdos137.Up Erdos137.Price
open Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.PrimeSplit
open Erdos137.Taps Erdos137.Taps.Panel
open Cone ProbeCalculus WindowPrice Profile
open Erdos364 Erdos364.Relative Erdos364.Stability Erdos364.Quadratic
open scoped Classical
noncomputable section
attribute [local instance] Reading.finite Reading.nonempty Joint.allProfiles
attribute [local instance] Signals.fin Signals.ne Signals.enum Signals.inh
variable {α : Type} [Fintype α] {m : α → ℕ} {k : ℕ}
variable {E F : Type} [Field E] [NumberField E] [IsGalois ℚ E] [IsTotallyComplex E]
  [Field F] [NumberField F] [Algebra F E]
  {K : Type} [Field K] [NumberField K] [Algebra K E] {r : 𝓞 F} (hr : r^2=3)
  {a : ℕ} {q : K} {i : FinitePlace K → Fin 12}
  {X Y N M : ℕ} [NeZero M] {ζ : E} (hζ : IsPrimitiveRoot ζ M) {t : ℝ}
  (V U : Whole m k → Actual E) (fee : Whole m k → ℝ)
  (D : ∀ j : Whole m k, LeafData hζ t X Y (V j) (fee j))
  (A : Arrangement hζ V U fee D)
  (v : FinPlace E) {P : Jets.Prism v.resPrime E}
  (L : GraphIndex (Whole m k) (Coordinates (2*N) (Whole m k)) → Coordinates (2*N) (Whole m k) → 𝓞 E)
  (o : Option (Whole m k) → ℕ)
local notation "fl" => mixedFlag a r hr (algebraMap K E q) (i ∘ belowPlace (algebraMap K E))
local notation "I₀" => GraphIndex (Whole m k) (Coordinates (2*N) (Whole m k))
local notation "Γ" => (I₀) ⊕ Coordinates (2*N) (Whole m k)


open Filter Erdos137.Scalar.Frame.Cold Erdos137.Scalar.Frame.Cold.Shadow
variable {G s : ℕ} {W : WindowPrice.System E} {Z : Type} [Fintype Z]
  {top : Option (Whole m k) → ℝ} {R : ℝ}
variable {hζ V U fee D A o}

namespace StageRun
variable (u : StageRun W A o Z G N s top R)
local notation "rx" => Run.read (a:=a) (q:=q) (i:=i) hr hζ V U fee D A L u.c

def pureCharge (b : ℝ) := ((rx).cold W - b) / u.p.signals.scale

def mixedCharge (f : Flag F) (b : ℝ) :=
  (W.C.cost (u.blend L f) - b - W.C.cost u.reserve) / u.p.signals.scale

theorem cold_eq (b : ℝ) :
    u.cold (a:=a) (q:=q) (i:=i) hr L v =
    u.mixedCharge L (fl v) b - u.pureCharge (a:=a) (q:=q) (i:=i) hr L b -
      panelMass (t:=t) N X U top := by
  unfold cold coldGap mixedCharge pureCharge
  rw [← sub_div]
  congr 2
  ring
end StageRun
end
end Erdos137.Price
#print axioms Erdos137.Price.StageRun.cold_eq

namespace Erdos137.Price.D5
open NumberField Finset Matrix Erdos137.Relative Erdos137.Up
open Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Polar
open OAI.NumberTheory.Transcendence.Arith Erdos364.Relative
open Erdos137.Calibration Clear
open scoped Classical
noncomputable section
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F]
  {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {n : ℕ} (L : I → Coordinates n J → 𝓞 E) (o : Option J → ℕ)
set_option linter.unusedSectionVars false

theorem ordered_pure (ho : Function.Injective o) {top : Option J → ℝ} {H c : ℝ}
    (hp : Pace o top H c) :
    paceDepth I n top H ∘ arrange (pureKey I n o) ∈
      orderedBox (Fintype.card (I ⊕ Coordinates n J)) H := by
  have hh (x : I ⊕ Coordinates n J) : paceDepth I n top H x ∈ Set.Icc 0 H := by
    rcases x with x|x
    · exact ⟨by change 0 ≤ H; linarith only [hp.nn,hp.lo none,hp.hi none],le_rfl⟩
    change top (part x) ∈ Set.Icc 0 H
    exact ⟨by linarith only [hp.nn,hp.lo (part x)], by linarith only [hp.nn,hp.hi (part x)]⟩
  have hs (x y : I ⊕ Coordinates n J) (he : pureKey I n o x ≤ pureKey I n o y) :
      paceDepth I n top H y ≤ paceDepth I n top H x := by
    rcases x with x|x
    · exact (hh y).2
    rcases y with y|y
    · simp [pureKey] at he
    change o (part x) + 1 ≤ o (part y) + 1 at he
    rcases (Nat.le_of_succ_le_succ he).eq_or_lt with h|h
    · exact le_of_eq (congrArg top (ho h).symm)
    change top (part y) ≤ top (part x)
    linarith only [hp.nn,hp.spaced _ _ h]
  exact ⟨fun _ _ hij => hs _ _ (arrange_mono _ hij), fun _ => hh _⟩

theorem ordered_hot (ho : Function.Injective o) {top : Option J → ℝ} {H c : ℝ}
    (hp : Pace o top H c) {f : Flag F} (hw : (n:ℝ)/2*f.w ≤ c) :
    panelDepth top H n f I ∘ arrange (hotKey o I n) ∈
      orderedBox (Fintype.card (I ⊕ Coordinates n J)) H :=
  ⟨fun _ _ hij => panel_order ho hp hw _ _ (arrange_mono _ hij),fun _ => hp.panel hw _⟩

theorem sizes_le (b : J → ℝ) (hb : ∀ x, 0 ≤ b x) (σ : E →+* ℂ)
    (i : GraphIndex J I ⊕ I) : 1 ≤ baseSizes E I b σ i := by
  apply Real.one_le_exp_iff.mpr
  rcases i with (i|i)|i
  · exact hb i
  · exact le_rfl
  exact le_rfl

variable [IsGalois ℚ E] {t : ℝ} (d : Mesh t)
  (q : Gal(E/ℚ) → ↥d.s → I → ℕ) (N : ℕ)
local notation "Rk" => Fintype.card (I ⊕ Coordinates n J)

def doubledJet (a : Bool) (M : Matrix (I ⊕ Coordinates n J) (I ⊕ Coordinates n J) (𝓞 E))
    (key : I ⊕ Coordinates n J → ℕ) (i : Fin (Rk+Rk)) :=
  ∑ τ, ∑ x, (pivotSum (couple a (orderedMatrix M key))
    (selectors E (transport (arrange key) (outerOrder (Coordinates n J) (q τ x)))) N i : ℝ)
    * (d.band x).len

theorem doubled_pure (i : FeeIndex I n J) :
    doubledJet d q N false (pureMatrix L) (pureKey I n o) (i.castAdd Rk) =
      serialWeight d L o q N i := by
  simp only [doubledJet,orderedMatrix,pure_pivot,serialWeight,item]

theorem doubled_mixed (M : Matrix (I ⊕ Coordinates n J) (I ⊕ Coordinates n J) (𝓞 E))
    (key : I ⊕ Coordinates n J → ℕ) (i : FeeIndex I n J) :
    doubledJet d q N true M key (i.castAdd Rk) = 0 := by
  refine sum_eq_zero fun τ _ => sum_eq_zero fun x _ => ?_
  rw [mixed_zero _ _ (fun j => by simp [transport]),zero_mul]

end
end Erdos137.Price.D5
#print axioms Erdos137.Price.D5.doubled_pure
#print axioms Erdos137.Price.D5.doubled_mixed
#print axioms Erdos137.Price.D5.ordered_hot
#print axioms Erdos137.Price.D5.ordered_pure

namespace Erdos137.Price.D5
open NumberField Finset Matrix Erdos137.Relative Erdos137.Up
open Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Polar
open OAI.NumberTheory.Transcendence.Arith Erdos364.Relative
open Erdos137.Calibration Clear
open scoped Classical
noncomputable section
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F]
  {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {n : ℕ} (L : I → Coordinates n J → 𝓞 E) (o : Option J → ℕ)
  [IsGalois ℚ E] {t : ℝ} (d : Mesh t) (q : Gal(E/ℚ) → ↥d.s → I → ℕ) (N : ℕ)
  (s : (E →+* ℂ) → I ⊕ Coordinates n J → ℝ) (δ B : ℝ)
set_option linter.unusedSectionVars false
local notation "Rk" => Fintype.card (I ⊕ Coordinates n J)
def doubledGain (a : Bool) (M : Matrix (I ⊕ Coordinates n J) (I ⊕ Coordinates n J) (𝓞 E))
    (key : I ⊕ Coordinates n J → ℕ) :=
  gainFull (couple a (orderedMatrix M key))
    (fun σ => jointSizes (orderedSizes s key σ) δ) B

theorem doubled_lower (h : Fin Rk → ℝ) :
    mainBill (padHeight h) (doubledGain s δ B false (pureMatrix L) (pureKey I n o))
      (doubledJet d q N false (pureMatrix L) (pureKey I n o)) =
    mainBill h (gain (pureMatrix L) s (pureKey I n o) B) (serialWeight d L o q N) := by
  rw [doubledGain,pure_bill]
  simp only [doubled_pure] <;> rfl

theorem doubled_upper (M : Matrix (I ⊕ Coordinates n J) (I ⊕ Coordinates n J) (𝓞 E))
    (key : I ⊕ Coordinates n J → ℕ)
    (hm : M.det = 1) (hs : ∀ σ i, 1 ≤ s σ i) (hδ : 0 < δ)
    (h : Fin Rk → ℝ) {H : ℝ} (hh : h ∈ orderedBox Rk H) :
    mainBill (padHeight h) (doubledGain s δ B true M key)
        (doubledJet d q N true M key) ≤
    mainBill h (gain M s key B) 0 + massError E δ H Rk := by
  apply mixed_bill (orderedMatrix M key) (orderedSizes s key) δ B H h _
  · rw [orderedMatrix,det_submatrix_equiv_self,hm]; exact one_ne_zero
  · exact fun σ _ => hs σ _
  · exact hδ
  · exact hh
  exact doubled_mixed d q N M key

end
end Erdos137.Price.D5
#print axioms Erdos137.Price.D5.doubled_lower
#print axioms Erdos137.Price.D5.doubled_upper

namespace Erdos137.Price.D5
open NumberField Real Filter Topology
noncomputable section
variable (E : Type) [Field E] [NumberField E]
theorem mass_small (H : ℝ) (n : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ D : ℝ in atTop, massError E (exp (-D)) H n ≤ η := by
  have hs : ContinuousAt (fun δ : ℝ => massError E δ H n) 0 := by
    unfold massError
    fun_prop (disch:=norm_num)
  have hz : massError E 0 H n = 0 := by simp [massError]
  have h := hs.tendsto.comp tendsto_exp_neg_atTop_nhds_zero
  change Tendsto (fun D : ℝ => massError E (exp (-D)) H n) atTop (𝓝 (massError E 0 H n)) at h
  rw [hz] at h
  exact (h.eventually (gt_mem_nhds hη)).mono fun _ e => le_of_lt e
end
end Erdos137.Price.D5
#print axioms Erdos137.Price.D5.mass_small
