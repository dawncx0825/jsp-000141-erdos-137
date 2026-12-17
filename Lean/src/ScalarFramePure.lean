import ScalarFrameCold
import Mathlib.LinearAlgebra.Dimension.RankNullity

namespace Erdos137.Scalar.Frame
open Module NumberField Finset
open scoped Classical
noncomputable section
variable {E I N : Type} [Field E] [Fintype I] [Fintype N]
  [DecidableEq I] [DecidableEq N] (L : I → N → E) (q : I → ℕ) (h : ℕ)

/-- Quotient by the difference forms, before changing any metric. -/
def releaseRows : ((I ⊕ N) → E) →ₗ[E] (N → E) where
  toFun x := (fun a => x (.inr a)) + ∑ i, x (.inl i) • L i
  map_add' x y := by
    simp only [Pi.add_apply,add_smul,sum_add_distrib]
    ext j
    simp only [Pi.add_apply]
    abel
  map_smul' a x := by
    simp only [Pi.smul_apply,smul_eq_mul,mul_smul,RingHom.id_apply,smul_add,smul_sum]
    rfl

def xcoord (E N : Type) [Field E] [DecidableEq N] (i : I) : I ⊕ N → E :=
  Pi.single (.inl i) 1

def ycoord (x : N → E) : I ⊕ N → E := Sum.elim (fun _ => 0) x

def diffForm (L : I → N → E) (i : I) : I ⊕ N → E :=
  xcoord E N i - ycoord (L i)

def markedRows (E N : Type) [Field E] [DecidableEq N] (q : I → ℕ) (h : ℕ) :=
  Submodule.span E (Set.range (fun i : Live q h => xcoord E N i.val))

def pureSpace (W : Submodule E (N → E)) := W.comap (releaseRows L)

omit [Fintype N] in
theorem release_x (i : I) : releaseRows L (xcoord E N i) = L i := by
  change (fun a => xcoord E N i (.inr a)) + ∑ j, xcoord E N i (.inl j) • L j = _
  rw [sum_eq_single i]
  · simp [xcoord]; rfl
  · intro j _ hj
    have he : Sum.inl (β:=N) j ≠ .inl i := fun h => hj (Sum.inl.inj h)
    simp [xcoord,Pi.single_eq_of_ne he]
  simp

omit [Fintype N] [DecidableEq N] [DecidableEq I] in
theorem release_y (x : N → E) : releaseRows L (ycoord x) = x := by
  simp [releaseRows,ycoord]

omit [Fintype N] in
theorem release_diff (i : I) : releaseRows L (diffForm L i) = 0 := by
  rw [diffForm,map_sub,release_x,release_y,sub_self]

omit [Fintype N] in
theorem release_layer : (markedRows E N q h).map (releaseRows L) = layer L q h := by
  rw [markedRows,Submodule.map_span,← Set.range_comp]
  simp only [Function.comp_def,release_x,layer]

theorem marked_free (hi : LinearIndependent E (fun i : Live q h => L i.val)) :
    Disjoint (markedRows E N q h) (LinearMap.ker (releaseRows L)) := by
  apply Submodule.disjoint_ker_of_finrank_le
  rw [release_layer,layer,finrank_span_eq_card hi]
  exact finrank_range_le_card _

theorem pure_rank (hi : LinearIndependent E (fun i : Live q h => L i.val))
    (W : Submodule E (N → E)) :
    finrank E (↥(markedRows E N q h ⊓ pureSpace L W)) =
      finrank E (↥(layer L q h ⊓ W)) := by
  have hd : Disjoint (markedRows E N q h ⊓ pureSpace L W) (LinearMap.ker (releaseRows L)) :=
    (marked_free L q h hi).mono_left inf_le_left
  have he := LinearMap.finrank_range_of_inj (LinearMap.injective_domRestrict_iff.mpr hd)
  rw [LinearMap.range_domRestrict,pureSpace,← Submodule.map_inf_eq_map_inf_comap,release_layer] at he
  exact he.symm

theorem early_zero (hi : LinearIndependent E (fun i : Live q h => L i.val)) (s : Set I) :
    markedRows E N q h ⊓ Submodule.span E (diffForm L '' s) = ⊥ := by
  apply disjoint_iff.mp
  refine (marked_free L q h hi).mono_right (Submodule.span_le.mpr ?_)
  rintro _ ⟨i,_,rfl⟩
  exact release_diff L i

def reserve (E N : Type) [Field E] : ((N ⊕ N) → E) →ₗ[E] (N → E) :=
  LinearMap.pi fun i => LinearMap.proj (.inr i)

omit [Fintype N] [DecidableEq N] in
theorem mixed_zero (s : Set (N → E))
    (W : Submodule E (N ⊕ N → E)) (hw : W ≤ LinearMap.ker (reserve E N)) :
    W ⊓ Submodule.span E ((fun x => Sum.elim x x) '' s) = ⊥ := by
  apply bot_unique
  rintro x ⟨hx,hy⟩
  have hz : reserve E N x = 0 := hw hx
  have hr : ∀ i, x (.inl i) = x (.inr i) := by
    clear hz hx
    induction hy using Submodule.span_induction with
    | mem x hx => obtain ⟨x,_,rfl⟩ := hx; exact fun _ => rfl
    | zero => exact fun _ => rfl
    | add x y _ _ h g => exact fun i => congrArg₂ (· + ·) (h i) (g i)
    | smul a x _ h => exact fun i => congrArg (a • ·) (h i)
  change x = 0
  ext i
  cases i with
  | inl j => exact (hr j).trans (congrFun hz j)
  | inr j => exact congrFun hz j

end
end Erdos137.Scalar.Frame

namespace Erdos137.Scalar.Frame
open Module NumberField Finset
open scoped Classical
noncomputable section
variable {E I N : Type} [Field E] [Fintype I] [Fintype N]
  [DecidableEq I] [DecidableEq N] (L : I → N → E)

omit [Fintype N] in
theorem restore_rows (x : I ⊕ N → E) :
    (∑ i, x (.inl i) • diffForm L i) + ycoord (releaseRows L x) = x := by
  funext a
  rw [Pi.add_apply,Finset.sum_apply]
  cases a with
  | inl j =>
    rw [sum_eq_single j]
    · simp [diffForm,xcoord,ycoord]
    · intro i _ hi
      have h : Sum.inl (β:=N) j ≠ .inl i := fun e => hi (Sum.inl.inj e).symm
      simp [diffForm,xcoord,ycoord,Pi.single_eq_of_ne h]
    simp
  | inr j =>
    simp only [diffForm,xcoord,ycoord,Pi.smul_apply,Pi.sub_apply,Sum.elim_inr,releaseRows,
      LinearMap.coe_mk,AddHom.coe_mk,Pi.add_apply,Finset.sum_apply,smul_eq_mul]
    simp [Finset.sum_neg_distrib]

omit [Fintype N] in
theorem pure_eq (W : Submodule E (N → E)) :
    pureSpace L W = Submodule.span E (Set.range (diffForm L) ∪ (ycoord '' (W : Set (N → E)))) := by
  apply le_antisymm
  · intro x hx
    rw [← restore_rows L x]
    refine Submodule.add_mem _ (Submodule.sum_mem _ ?_) (Submodule.subset_span
      (Or.inr ⟨releaseRows L x,hx,rfl⟩))
    exact fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl ⟨i,rfl⟩))
  apply Submodule.span_le.mpr
  rintro _ (⟨i,rfl⟩|⟨x,hx,rfl⟩)
  · change releaseRows L (diffForm L i) ∈ W
    rw [release_diff]
    exact W.zero_mem
  change releaseRows L (ycoord x) ∈ W
  rwa [release_y]

variable {J : Type} [Fintype J] [DecidableEq J] (n : ℕ)
    (R : I → Coordinates n J → E) (q : I → ℕ) (h : ℕ) (o : Option J → ℕ)

def pureAt (b : Option J) :=
  (finrank E (↥(markedRows E (Coordinates n J) q h ⊓
     pureSpace R (flagBelow E (n+1) o (o b + 1)))):ℝ) -
   (finrank E (↥(markedRows E (Coordinates n J) q h ⊓
     pureSpace R (flagBelow E (n+1) o (o b)))):ℝ)

theorem pure_at (hi : LinearIndependent E (fun i : Live q h => R i.val)) (b : Option J) :
    pureAt n R q h o b = changeAt E n o (layer R q h) b := by
  rw [pureAt,pure_rank R q h hi,pure_rank R q h hi]
  rfl

end
end Erdos137.Scalar.Frame


namespace Erdos137.Scalar.Frame
open Erdos137.Up Finset NumberField
open scoped Classical
noncomputable section
variable {J E : Type} {n : ℕ} [Field E] [NumberField E] [Fintype J] [DecidableEq J]
  [IsGalois ℚ E] {t : ℝ}

def pureBeta {I : Type} [Fintype I] [DecidableEq I] (m : Mesh t) (N : ℕ) (o : Option J → ℕ)
    (L : I → Coordinates n J → E) (H : Gal(E/ℚ) → ↥m.s → I → ℕ)
    (b : Option J) : ℝ :=
  ∑ σ, ∑ x : ↥m.s, (∑ k ∈ range N,
    pureAt n L (H σ x) (k+1) o b) * (m.band x).len

omit [IsGalois ℚ E] in
theorem pureBeta_eq {I : Type} [Fintype I] [DecidableEq I] (m : Mesh t)
    (N : ℕ) (o : Option J → ℕ) (L : I → Coordinates n J → E) (H : Gal(E/ℚ) → ↥m.s → I → ℕ)
    (h : ∀ σ x b, LinearIndependent E (fun i : Live (H σ x) (b+1) => L i.val)) :
    pureBeta m N o L H = beta m N o L H := by
  funext b
  simp only [pureBeta,fun σ x k => pure_at n L (H σ x) (k+1) o (h σ x k) b,beta]

end
end Erdos137.Scalar.Frame

namespace Erdos137.Scalar.Frame
open Erdos137.Relative Erdos137.Shift.Band Sink Erdos137.Price Erdos137.Shift
open NumberField Finset Module Erdos137.Up Sink.Cyclotomic
open scoped Classical
noncomputable section
variable {E F : Type} [Field E] [NumberField E] {M X Z r q : ℕ} [NeZero M]
  {ζ : E} {hζ : IsPrimitiveRoot ζ M} {hm : M.Prime} {hf : (X:ℝ) < M-1}
  [Field F] [NumberField F] [Algebra F E]
  [IsGalois ℚ E] [IsGalois F E] {hF : finrank ℚ F = 2}
  {Y : ℝ} {A : Gal(E/F) × Bool → Matrix (Fin 2) (Fin 2) E} {hd : ∀ j, (A j).det ≠ 0}
  {p : (family hζ hm hf hF Y A hd).Table} {Q : Boards hζ hm hf hF Y Z}
  (d : Display hζ hm hf hF Y A hd r q True p Q)
  {w k : ℕ} (hw : 2*Z ≤ k*w) {t : ℝ} (ht : (X:ℝ) ≤ t) (hx : 1 ≤ (X:ℝ))
  {u : E} {hu : u^2=3}
  (P : Layout (family hζ hm hf hF Y A hd) Q r q w k t
    (mainMeter (2*(r*q)) u) (mainMeter_det hu (2*(r*q))))

set_option maxHeartbeats 3000000 in
include d hw ht hx in
theorem pure_beta (l : ℕ) :
    let C := family hζ hm hf hF Y A hd
    let act := fun i (j : C.J i) => baseEquiv hF ((C.slice i).label j)
    let n := 2*(r*q)
    let V := Erdos137.Up.entry hζ hm hf C (fun i => i.val) act Q r n w k t
    let U := exitRow hζ hm hf C (fun i => i.val) act Q r n w k t
    let J := Inputs C r n k
    let o := sequence (hu:=hu) P
    ∀ (fee : J → ℝ) (D : ∀ i, LeafData hζ t X Z (V i) (fee i))
      (a : Arrangement hζ V U fee D)
      (z : J → ℕ) (B : Coordinates n J → Coordinates n J → 𝓞 E)
      (hi : ∀ i j, IsIntegral ℤ ((z i:E)*rows P l i j)), (∀ i, 0 < z i) →
    pureBeta a.m (Fintype.card (Parts X Z)) o (graphField (rows P l) z B hi)
      (fun σ x => graphOrder (fun i => a.orders i σ x)) =
      budgetB (finrank ℚ E) n (Trace.profile X) (fun j => packet hζ 1 t (U j)) := by
  intro C act n V U J o fee D a z B hi hz
  refine Eq.trans (pureBeta_eq a.m _ o _ _ ?_) (actual_beta (hu:=hu) d hw ht hx P l fee D a z B hi hz)
  intro σ x b
  have hv := a.m.ge x x.property
  have ht' : x.val < t := (a.m.lt _ x.property).trans_le (a.m.top _ x.property)
  have hc := counted d w k t ht σ (zero_lt_one.trans_le hv)
  have he : (fun i => a.orders i σ x) = (fun i => cutVal t σ x (V i)) := by
    funext i
    have hs := a.orders_spec i σ x (u:=x) ⟨le_rfl,a.m.lt _ x.property⟩
    exact Nat.cast_injective (R:=ℝ) (hs.trans ((hc i).1.trans (ite_eq_left ht')).symm)
  rw [he]
  exact ((actual_pivots (hu:=hu) d hw ht P l σ hv b).graph z B hi hz
    (sequence_injective (hu:=hu) P)).2.1

end
end Erdos137.Scalar.Frame
