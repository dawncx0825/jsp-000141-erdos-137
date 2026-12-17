import PriceLocalDet
import PriceWalk

namespace Erdos137.Price
open NumberField Finset MeasureTheory Erdos137.Shift Pair Erdos137.Up
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical
noncomputable section
variable {E : Type} [Field E] [NumberField E] (v : FinPlace E)
  {T : ℝ} {D : ℕ}

private def onOne : JumpTest where
  I := Unit
  pos := fun _ => 1
  coeff := fun _ => 1
  positive := fun _ => one_pos
  finite := fun _ => Set.toFinite _
  small := summable_of_hasFiniteSupport (Set.toFinite _)

private theorem onOne_eq (u : ℝ) : onOne.eval u = if 1 ≤ u then 1 else 0 := by
  by_cases h : 1 ≤ u
  · have hs : onOne.trunc u = {()} := by
      ext i
      rw [JumpTest.mem_trunc]
      change 1 ≤ u ↔ (show Unit from i) ∈ ({()} : Finset Unit)
      exact iff_of_true h (mem_singleton.mpr (Subsingleton.elim _ _))
    rw [JumpTest.eval,hs,ite_eq_left h]
    change (∑ _i ∈ ({()} : Finset Unit), (1:ℝ)) = 1
    rw [sum_singleton]
  have hs : onOne.trunc u = ∅ := by
    ext i
    rw [JumpTest.mem_trunc]
    exact iff_of_false h (notMem_empty _)
  rw [JumpTest.eval,hs,sum_empty,ite_eq_right h]

def markedRate (D : ℕ) (T : ℝ) (S : Actual E) (t : ℝ) :=
  ∑ x, (marks v D T t S x:ℝ)/(v.resPrime.val:ℝ)^x.1.val

theorem marked_eval (S : Actual E) (ht : 1 ≤ T) (hd : Nat.log v.resPrime.val ⌊T⌋₊ ≤ D)
    (hc : ∀ σ u, 0 < u → (cutVal T σ u S:ℝ) = observe T S σ u) :
    Eval (1/(v.resPrime.val:ℝ)) 1 (markedRate v D T S) (galRank 1 T S) := by
  have hp := v.resPrime.prop
  have hp1 : (1:ℝ) ≤ v.resPrime.val := by exact_mod_cast hp.one_lt.le
  have hp0 := zero_lt_one.trans_le hp1
  have hi : T < (v.resPrime.val:ℝ)^(D+1) :=
    (ramDepth_lt hp T).trans_le (pow_le_pow_right₀ hp1 (Nat.succ_le_succ hd))
  have hs := Eval.sum univ (fun g _ => strips hp T (S g) onOne ht
    (fun u _ hu => by rw [onOne_eq,ite_eq_right hu.not_ge]) (Nat.zero_le _) hi)
  have he (g) : contact 1 T (S g).eval onOne.eval 1 = second 1 T (S g).eval := by
    rw [contact,second]
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le ht]
    intro u hu
    simp only [Nat.cast_one,div_one,onOne_eq,ite_eq_left hu.1,mul_one]
  simp only [Nat.add_zero,Nat.sub_zero,pow_zero,he] at hs
  let f := fun t : ℝ => ∑ g, ∑ s ∈ range (D+1),
    sample v.resPrime.val T (S g) s t * sample v.resPrime.val T onOne s t / (v.resPrime.val:ℝ)^s
  have eq : ∀ᵐ t : ℝ, t ∈ Set.uIoc (1/(v.resPrime.val:ℝ)) 1 → markedRate v D T S t = f t := by
    filter_upwards [atLevel_ae v (zero_lt_one.trans_le ht)] with t hw
    rw [Set.uIoc_of_le (div_le_self zero_le_one hp1)]
    intro ht'
    have ht0 : 0 < t := lt_trans (by positivity) ht'.1
    unfold markedRate f
    rw [Fintype.sum_prod_type,sum_comm]
    refine sum_congr rfl fun g _ => ?_
    rw [← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun s _ => ?_
    have h1 : 1 ≤ (v.resPrime.val:ℝ)^s.val/t :=
      (one_le_div ht0).mpr (ht'.2.trans (one_le_pow₀ hp1))
    rw [marks,hc _ _ (zero_lt_one.trans_le h1),← hw S D (s,g)]
    simp only [atLevel,sample,onOne_eq,ite_eq_left h1]
    split <;> simp
  have ha : markedRate v D T S =ᵐ[volume.restrict (Set.uIoc (1/(v.resPrime.val:ℝ)) 1)] f :=
    (ae_restrict_iff' measurableSet_uIoc).mpr eq
  exact ⟨hs.int.congr_ae ha.symm,
    (intervalIntegral.integral_congr_ae eq).trans hs.val⟩

end
end Erdos137.Price
#print axioms Erdos137.Price.marked_eval

namespace Erdos137.Scalar.Frame
open Erdos137.Relative Erdos137.Shift Erdos137.Shift.Band Sink
open OAI.NumberTheory.Transcendence.Arith NumberField Finset Module Real
open scoped Classical
noncomputable section

variable {E I G : Type} [Field E] [NumberField E] [Fintype I] {X M Z r q w k : ℕ}
  {F : Family G E I X} {Y : ℝ} {h : I → (ZMod M)ˣ} {hm : M.Prime} {hf : (X:ℝ) < M-1}
  {Q : ∀ i, Lines (F.J i) (orbit hm hf (h i)) Y Z} {t : ℝ}
  {u : E} {hu : u^2=3}
  (P : Layout F Q r q w k t (mainMeter (2*(r*q)) u) (mainMeter_det hu (2*(r*q))))
  (l : ℕ) (σ : ∀ i, F.J i → Gal(E/ℚ))
  (V : Inputs F r (2*(r*q)) k → Price.Actual E)
  (z : Inputs F r (2*(r*q)) k → ℕ) (v : FinPlace E)

def scaledDetRate (D : ℕ) (T a : ℝ) :=
  localDetRate (hu:=hu) P l σ v D a - ∑ i,
    (-log (v.abv (z i))) * Price.markedRate v D T (V i) a

theorem scaledDet_eval {D : ℕ} {T : ℝ} (p : Inputs F r (2*(r*q)) k → Profile)
    (hx : 1 ≤ X) (ht : 1 ≤ T)
    (hd : Nat.log v.resPrime.val X ≤ D) (hd' : Nat.log v.resPrime.val ⌊T⌋₊ ≤ D)
    (hr : ∀ i, (p i).R = Price.galRank 1 T (V i))
    (hc : ∀ i σ u, 0 < u → (Up.cutVal T σ u (V i):ℝ) = Up.observe T (V i) σ u) :
    Pair.Eval (1/(v.resPrime.val:ℝ)) 1 (scaledDetRate (hu:=hu) P l σ V z v D T)
      (scaledDet (hu:=hu) P l σ p z v) := by
  have hs := Pair.Eval.sum univ fun i _ =>
    (Price.marked_eval v (V i) ht hd' (hc i)).mul (-log (v.abv (z i)))
  have he (i) : -log (v.abv (z i)) * Price.galRank 1 T (V i) =
      (p i).R * (-log (v.abv (z i))) := by rw [hr,mul_comm]
  rw [sum_congr rfl (fun i _ => he i)] at hs
  exact (localDet_eval (hu:=hu) P l σ v hx hd).sub hs

end
end Erdos137.Scalar.Frame
#print axioms Erdos137.Scalar.Frame.scaledDet_eval
