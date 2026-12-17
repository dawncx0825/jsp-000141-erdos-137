import OAI.NumberTheory.Beal.JetBounds.Cover
import OAI.NumberTheory.Beal.WindowPrice.Sees
namespace Erdos137.Scalar.Frame.Cold.Prior
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Jets
open scoped Classical BigOperators
noncomputable section
variable {K X : Type} [Field K] [NumberField K] [Finite X] [Nonempty X] {A : Env X}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}

open Real Profile
variable {W : World L.series} {z : W.Val (fun _ => X)} {J : Sector}
  {x a : X → 𝓞 K} {D : Band} {t : ℝ}

omit [Nonempty X] in
theorem hide [L.WindowLaws] (hz : W.Assigns (fun _ => A) z) (ht : A.Typed J x)
    (hd : 0 ≤ t) (hl : ∀ y, x y ≠ 0 → t*D.hi ≤ κ * -log (v.abv (x y))) :
    L.RealizesProfile W (.full J) (D.up 0 t) (fun i w => x (z i w)) := by
  let s := (Set.finite_range x).toFinset
  let u (a : 𝓞 K) := fun i w => if x (z i w) = a then (1 : 𝓞 K) else 0
  have he : (fun i w => x (z i w)) = ∑ a ∈ s, a • u a := by
    funext i w
    have hm : x (z i w) ∈ s := (Set.Finite.mem_toFinset _).mpr (Set.mem_range_self _)
    simp [u,Finset.sum_apply,smul_eq_mul,hm]
  rw [he]
  refine ScaledModel.RealizesProfile.sum fun a ha => ?_
  obtain ⟨y,rfl⟩ := (Set.Finite.mem_toFinset _).mp ha
  have hw : L.RealizesProfile W (.full J) (D.up 0 0) (u (x y)) := by
    refine ScaledModel.RealizesProfile.of_nonpos
      ((hz.typed (.of_forall fun _ => ht)).map
        (fun _ b => if b = x y then (1 : 𝓞 K) else 0))
      (hz.zero.map (fun _ c => if x c = x y then (1 : 𝓞 K) else 0))
      (D.window_up ..).toRadial ?_
    intro r hr
    by_cases h : r ∈ D
    · rw [D.up_of_mem _ _ h,max_self]
    rw [D.up_of_notMem _ _ h]
  refine hw.smul_boost (D.window_up ..).toRadial (D.window_up ..).toRadial ?_
  intro hn r hr hp
  by_cases h : r ∈ D
  · rw [D.up_of_mem _ _ h,D.up_of_mem _ _ h,max_self,max_eq_right hd,zero_add,le_div_iff₀ hr]
    exact (mul_le_mul_of_nonneg_left h.2.le hd).trans (hl y hn)
  rw [D.up_of_notMem _ _ h] at hp
  exact hp.false.elim

end
end Erdos137.Scalar.Frame.Cold.Prior
