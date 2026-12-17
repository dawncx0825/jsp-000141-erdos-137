import PriceObserve
import PricePrism
import ContactReady

namespace Erdos137.Price
open Real Finset NumberField Erdos137.Relative Erdos137.Scalar Erdos137.Up
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.Jets
open scoped Classical
noncomputable section

section
variable {I J : Type} [Fintype I] [Fintype J] (f : I → J) (m : I → ℕ)

def scatter (j : J) := if h : ∃ i, f i = j then m h.choose else 0

theorem scatter_apply (hi : Function.Injective f) (i : I) : scatter f m (f i) = m i := by
  have he : ∃ x, f x = f i := ⟨i,rfl⟩
  rw [scatter,dite_eq_left he,hi he.choose_spec]

theorem scatter_sum (hi : Function.Injective f) (q : J → ℝ) :
    (∑ j, (scatter f m j : ℝ)*q j) = ∑ i, (m i:ℝ)*q (f i) := by
  rw [← sum_subset (subset_univ (univ.image f)),sum_image hi.injOn]
  · simp only [scatter_apply f m hi]
  · intro j _ hj
    have he : ¬∃ i, f i = j := by simpa using hj
    rw [scatter,dite_eq_right he,Nat.cast_zero,zero_mul]

theorem scatter_contact (hi : Function.Injective f) (κ : J → J → ℝ) :
    contact κ (fun j => (scatter f m j : ℝ)) =
      contact (fun x y => κ (f x) (f y)) (fun i => (m i : ℝ)) := by
  rw [contact,contact,contactForm,contactForm,scatter_sum f m hi]
  congr 1
  refine sum_congr rfl fun i _ => congrArg ((m i:ℝ)*·) ?_
  simpa only [mul_comm _ (κ _ _)] using scatter_sum f m hi (κ (f i))

end

variable {E F K : Type} [Field E] [NumberField E] [Field F] [NumberField F]
  [Algebra F E] [IsGalois ℚ E] (v : FinPlace E) {D : ℕ} (hd : 3 ≤ D)

abbrev FirstFiber (F : Type) [Field F] [NumberField F] [Algebra F E] (v : FinPlace E) :=
  Relative.Branch E ((emb v 1).comp (algebraMap F E))

abbrev ActiveCore (F : Type) [Field F] [NumberField F] [Algebra F E] (v : FinPlace E) :=
  Fin 4 × FirstFiber F v

def embedCore (x : ActiveCore F v) : Branch E D :=
  (⟨x.1.val,lt_of_lt_of_le x.1.isLt (Nat.succ_le_succ hd)⟩,(slotEquiv v).symm x.2.val)

theorem embed_value (x : ActiveCore F v) :
    realSlot v (embedCore v hd x) = (x.1.val,x.2.val) :=
  Prod.ext rfl ((slotEquiv v).apply_symm_apply _)

theorem embed_inj : Function.Injective (embedCore (F:=F) v hd) := by
  intro x y he
  have hh := congrArg (realSlot v) he
  rw [embed_value,embed_value] at hh
  exact Prod.ext (Fin.ext (congrArg Prod.fst hh)) (Subtype.ext (congrArg Prod.snd hh))

def core (F : Type) [Field F] [NumberField F] [Algebra F E] (t : ℝ) : Branch E D → ℕ :=
  scatter (embedCore (F:=F) v hd) (fun x => bandLevel (t/(v.resPrime.val:ℝ)^x.1.val))

def meanOrder (Y : ℝ) (n : ℕ) (t : ℝ) (x : Branch E D) :=
  cutVal Y x.2 ((v.resPrime.val:ℝ)^x.1.val/t) (traceRow n)

omit [IsGalois ℚ E] in
theorem trace_observe (σ : Gal(E/ℚ)) (Y : ℝ) (n : ℕ) (u : ℝ) (hu : 0 < u) :
    observe Y (traceRow n) σ u = (if u < Y then (n * Trace.carry u:ℕ) else 0 : ℕ) := by
  simp only [observe,traceRow,traceTest_eval n hu.le,Nat.cast_ite,Nat.cast_mul,Nat.cast_zero]

theorem mean_value (x : Branch E D) (Y : ℝ) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    meanOrder v Y n t x =
      if (v.resPrime.val:ℝ)^x.1.val/t < Y then
        n * Trace.carry ((v.resPrime.val:ℝ)^x.1.val/t) else 0 := by
  have hp : (0:ℝ) < v.resPrime.val := by exact_mod_cast v.resPrime.prop.pos
  rw [meanOrder,cutVal,trace_observe _ _ _ _ (by positivity),Nat.floor_natCast]

theorem core_le (n : ℕ) {Y t : ℝ} (hY : 9 ≤ Y) (ht : 0 < t) (x : Branch E D) :
    n/2 * core v hd F t x ≤ meanOrder v Y n t x := by
  unfold core scatter
  split
  next hx =>
    conv_rhs => rw [← hx.choose_spec,mean_value v _ _ _ ht]
    let a := (v.resPrime.val:ℝ)^hx.choose.1.val
    have hp : (0:ℝ) < v.resPrime.val := by exact_mod_cast v.resPrime.prop.pos
    have ha : 0 < a := by unfold a; positivity
    change n/2*bandLevel (t/a) ≤ if a/t < Y then n * Trace.carry (a/t) else 0
    by_cases h : t/a ∈ Set.Ioc (3/25:ℝ) 1
    · have h₁ : 1 ≤ a/t := (one_le_div ht).mpr ((div_le_one ha).mp h.2)
      have h₂ : a/t ≤ 25/3 := (div_le_iff₀ ht).mpr (by linarith [(lt_div_iff₀ ha).mp h.1])
      rw [ite_eq_left (show a/t < Y by linarith)]
      refine le_trans ?_ (le_mul_of_one_le_right (Nat.zero_le _) (Trace.carryBand h₁ h₂))
      unfold bandLevel
      split_ifs <;> omega
    · have he : t/a ∉ Set.Ioc (3/10:ℝ) 1 := fun he => h ⟨lt_trans (by norm_num) he.1,he.2⟩
      simp [bandLevel,h,he]
  simp

end
end Erdos137.Price
#print axioms Erdos137.Price.core_le
