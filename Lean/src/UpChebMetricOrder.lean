import UpChebMetricPrefix

namespace Erdos137.Price.D5
open NumberField Finset Matrix Erdos137.Relative Erdos137.Up
open Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Polar
open OAI.NumberTheory.Transcendence.Arith Erdos364.Relative
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra F E]
  {γ J : Type} [Fintype γ] [Fintype J] [DecidableEq γ] [DecidableEq J]
  {n : ℕ} (o : Option J → ℕ)

def start (n l : ℕ) := 1 + (n+1)*l

def hotKey (γ : Type) (n : ℕ) : γ ⊕ Coordinates n J → ℕ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun i => start n (o none) + (n-i.val))
    (fun j => start n (o (some j))))

theorem start_step (n l : ℕ) : start n (l+1) = start n l + (n+1) := by
  simp only [start,Nat.mul_succ,Nat.add_assoc]

theorem start_lt {a b i : ℕ} (h : i ≤ n) :
    start n a + i < start n b ↔ a < b := by
  have h1 (k l : ℕ) (hk : k ≤ l) : start n k ≤ start n l :=
    Nat.add_le_add_left (Nat.mul_le_mul_left _ hk) _
  constructor
  · intro hh
    by_contra! e
    have := h1 _ _ e
    omega
  intro e
  have hh := h1 _ _ e
  change start n (a+1) ≤ start n b at hh
  rw [start_step] at hh
  omega

theorem start_lt' {a b : ℕ} : start n a < start n b ↔ a < b := start_lt (Nat.zero_le n)

theorem hot_cut (i : γ ⊕ Coordinates n J) (l : ℕ) :
    hotKey o γ n i < start n l ↔ pureKey γ n o i < l+1 := by
  rcases i with i|i|i
  · simp [hotKey,pureKey,start]
  · exact (start_lt (Nat.sub_le n i.val)).trans Nat.add_lt_add_iff_right.symm
  exact start_lt'.trans Nat.add_lt_add_iff_right.symm

theorem hot_range (i : γ ⊕ Coordinates n J) (l : ℕ) :
    start n l ≤ hotKey o γ n i ∧ hotKey o γ n i < start n (l+1) ↔
      pureKey γ n o i = l+1 := by
  rw [← not_lt,hot_cut,hot_cut]
  omega

theorem hot_row (ho : Function.Injective o) (i : γ ⊕ Coordinates n J) (u : Fin (n+1)) :
    hotKey o γ n i = start n (o none) + (n-u.val) ↔ i = Sum.inr (Sum.inl u) := by
  rcases i with i|i|i
  · simp [hotKey,start]; omega
  · simp only [hotKey,Sum.elim_inr,Sum.elim_inl,Sum.inr.injEq,Sum.inl.injEq,
      Nat.add_right_inj,Fin.ext_iff]; omega
  change start n (o (some i)) = _ ↔ _
  simp only [Sum.inr.injEq,reduceCtorEq,iff_false]
  intro e
  have h := (start_lt (Nat.sub_le n u.val) (a:=o none) (b:=o (some i))).mpr
  have he : o (some i) ≤ o none := le_of_not_gt (fun he => (h he).ne e.symm)
  have hf := start_lt' (n:=n) (a:=o (some i)) (b:=o none)
  have hg : o (some i) = o none := by omega
  exact (show some i ≠ none by simp) (ho hg)

end
end Erdos137.Price.D5
#print axioms Erdos137.Price.D5.hot_row



namespace Erdos137.Price.D5
open NumberField Finset Matrix Erdos137.Relative Erdos137.Up
open Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Polar
open OAI.NumberTheory.Transcendence.Arith Erdos364.Relative
open scoped Classical
noncomputable section
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra F E]
  {n d : ℕ} {J γ : Type} [Fintype J] [DecidableEq J] (o : Option J → ℕ) (hd : d ≤ n+1)
set_option linter.unusedSectionVars false

local notation "B₀" => Up.pick (prevMap o none) (Fin (n+1))
local notation "K" => hotKey o γ n

theorem covers_desc : Covers (embedMain J (Frame.restrict hd 1))
    (Sum.elim (fun i => n-i.val < d) (fun _ => False)) := by
  refine ⟨Sum.inl ∘ desc hd,Sum.inl_injective.comp (desc_inj hd),?_,?_⟩
  · rintro (i|j)
    · change n-i.val < d ↔ _
      constructor
      · exact fun h => ⟨⟨n-i.val,h⟩,congrArg Sum.inl (Fin.ext
          (show n-(n-i.val) = i.val by omega))⟩
      rintro ⟨l,hl⟩
      have hh : n-l.val = i.val := congrArg Fin.val (Sum.inl.inj hl)
      omega
    simp [Set.mem_range]
  intro i j
  cases j <;> simp [embedMain,Frame.restrict,Matrix.one_apply,eq_comm]

theorem covers_cut (ho : Function.Injective o) :
    Covers (Up.stack (B₀) (embedMain J (Frame.restrict hd 1)))
      (fun j => (K) (.inr j) < start n (o none) + d) := by
  refine (covers_prev o none).stack (covers_desc hd) ?_ ?_
  · rintro (i|i) <;> simp
  rintro (i|i)
  · simp [hotKey]
  simp only [hotKey,Sum.elim_inr,or_false]
  by_cases hi : o (some i) < o none
  · have := (start_lt' (n:=n)).mpr hi
    omega
  have hi' : o none < o (some i) := lt_of_le_of_ne (le_of_not_gt hi)
    (fun e => (show none ≠ some i by simp) (ho e))
  have he := (start_lt (Nat.le_refl n)).mpr hi'
  omega

theorem cut_rotate (M : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) :
    Up.stack (B₀) (embedMain J (Frame.restrict hd 1)) * fromBlocks M 0 0 1 =
    Up.stack (B₀) (embedMain J (Frame.restrict hd M)) := by
  ext i j
  simp only [Up.stack,Matrix.mul_apply,submatrix_apply,id_eq,Fintype.sum_sum_type]
  cases finSumFinEquiv.symm i <;> cases j <;>
    simp [Up.pick,embedMain,Frame.restrict,Matrix.one_apply,ite_mul,mul_ite]

end
end Erdos137.Price.D5
#print axioms Erdos137.Price.D5.covers_cut


namespace Erdos137.Price.D5
open NumberField Finset Matrix Erdos137.Relative Erdos137.Up
open Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Polar
open OAI.NumberTheory.Transcendence.Arith Erdos364.Relative
open scoped Classical
noncomputable section
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra F E]
  {α γ : Type} [Fintype α] [Fintype γ] [DecidableEq γ]
  {m : α → ℕ} {k n : ℕ} (f : Flag F)
set_option linter.unusedSectionVars false
variable (Y : γ → Coordinates n (Whole m k) → 𝓞 E) (o : Option (Whole m k) → ℕ)

variable (σ : E →+* ℂ) (s : (γ ⊕ Coordinates n (Whole m k)) → ℝ)

set_option maxHeartbeats 720000 in
theorem insert_full {U : Type} [Fintype U] [DecidableEq U] (a : U → (Whole m k)) :
    let e := Sum.map (id : γ → γ) (Sum.map (id : Fin (n+1) → Fin (n+1)) a)
    logNorm ((matrixAt (Matrix.of (hotRows f Y)) σ s).submatrix e id) = logNorm ((matrixAt (pureMatrix Y) σ s).submatrix e id) := by
  intro e
  let D := fromBlocks (1 : Matrix γ γ ℂ) 0 0
    (fromBlocks (rho n (complexFlag E f σ)) 0 0 (1 : Matrix U U ℂ))
  have hd : D.det = 1 := by
    unfold D
    rw [det_fromBlocks_zero₂₁,det_one,one_mul,det_fromBlocks_zero₂₁,
      complex_det,det_one,one_mul]
  rw [← log_unimod ((matrixAt (pureMatrix Y) σ s).submatrix e id) D hd]
  refine congrArg logNorm ?_
  ext (i|i|i) (j|j|j) <;>
    simp [D,← complex_power,Matrix.mul_apply,Fintype.sum_sum_type,e,matrixAt,
      hotRows,flagGrid,rightPad,pureMatrix,Matrix.one_apply,ite_mul,mul_ite]
  
theorem block_change (l : ℕ) :
    firstLog (matrixAt (Matrix.of (hotRows f Y)) σ s) (hotKey o γ n) (start n l) = firstLog (matrixAt (pureMatrix Y) σ s) (pureKey γ n o) (l+1) := by
  let U := {i : (Whole m k) // o (some i) < l}
  let a : U → (Whole m k) := Subtype.val
  have ha : Function.Injective a := Subtype.val_injective
  by_cases h : o none < l
  · let e := Sum.map (id : γ → γ) (Sum.map (id : Fin (n+1) → Fin (n+1)) a)
    have he : Function.Injective e :=
      Sum.map_injective.mpr ⟨Function.injective_id,Sum.map_injective.mpr ⟨Function.injective_id,ha⟩⟩
    have hP (i : (γ ⊕ Coordinates n (Whole m k))) : (pureKey γ n o) i < l+1 ↔ i ∈ Set.range e := by
      rcases i with i|i|i
      · exact iff_of_true (Nat.zero_lt_succ _) ⟨.inl i,rfl⟩
      · exact iff_of_true (Nat.add_lt_add_right h 1) ⟨.inr (.inl i),rfl⟩
      change o (some i)+1 < l+1 ↔ _
      rw [Nat.add_lt_add_iff_right]
      constructor
      · exact fun hi => ⟨.inr (.inr ⟨i,hi⟩),rfl⟩
      rintro (⟨j|j|j,hj⟩)
      · cases hj
      · cases hj
      cases hj
      exact j.property
    rw [firstLog_eq _ _ _ e he (fun i => (hot_cut o i l).trans (hP i)),
      firstLog_eq _ _ _ e he hP]
    exact insert_full f Y σ s a
  let e : γ ⊕ U → (γ ⊕ Coordinates n (Whole m k)) := Sum.map id (Sum.inr ∘ a)
  have he : Function.Injective e :=
    Sum.map_injective.mpr ⟨Function.injective_id,Sum.inr_injective.comp ha⟩
  have hP (i : (γ ⊕ Coordinates n (Whole m k))) : (pureKey γ n o) i < l+1 ↔ i ∈ Set.range e := by
    rcases i with i|i|i
    · exact iff_of_true (Nat.zero_lt_succ _) ⟨.inl i,rfl⟩
    · change o none+1 < l+1 ↔ _
      rw [Nat.add_lt_add_iff_right]
      exact iff_of_false h (by rintro ⟨j|j,hj⟩ <;> cases hj)
    change o (some i)+1 < l+1 ↔ _
    rw [Nat.add_lt_add_iff_right]
    constructor
    · exact fun hi => ⟨.inr ⟨i,hi⟩,rfl⟩
    rintro ⟨j|j,hj⟩
    · cases hj
    cases hj
    exact j.property
  rw [firstLog_eq _ _ _ e he (fun i => (hot_cut o i l).trans (hP i)),
    firstLog_eq _ _ _ e he hP]
  refine congrArg logNorm ?_
  ext (i|i) j <;> simp only [submatrix_apply,matrixAt,mul_diagonal] <;> rfl

end
end Erdos137.Price.D5
#print axioms Erdos137.Price.D5.block_change
