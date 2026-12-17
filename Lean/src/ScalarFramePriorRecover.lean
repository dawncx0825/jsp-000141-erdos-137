import OAI.NumberTheory.Beal.WindowPrice.Sees
import OAI.NumberTheory.Beal.ProbeCalculus.Tuples

namespace Erdos137.Scalar.Frame.Cold.Prior
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Real
open scoped Classical BigOperators
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {X Q P R : Type} [Finite X] [Nonempty X] {A : Env X}
  {J : Sector} {f : X → Q} {d T : ℝ}


theorem tap_raise [Finite Q] (hf : A.Typed J f) (hd : d ≤ T) :
    (Read.tap (up T) (fun _ => f) : Read L (fun _ => A)).UB
      (Read.tap (up d) (fun _ => f))
      (Asymptotic.const u (J.mass * (T-d) * log (Nat.card Q))) := by
  have hu := Read.tap_ub (L:=L) (up T) (up d) (.of_forall fun _ => hf)
  simp only [temp_up,max_eq_left (sub_nonneg.mpr hd),Sector.width_const,Asymptotic.mk_const] at hu
  refine hu.weaken (Asymptotic.const_le.mpr (mul_le_mul_of_nonneg_left
    (log_le_log ?_ ?_) (mul_nonneg J.mass_pos.le (sub_nonneg.mpr hd))))
  · exact_mod_cast (Set.ncard_pos (Set.finite_range f)).mpr (Set.range_nonempty f)
  exact_mod_cast Set.ncard_le_card (Set.range f)

theorem recover [Finite Q] [Finite P] [Finite R] (e : Q ≃ P × R)
    (hf : A.Typed J f) (hd : d ≤ T) {V W : Read L (fun _ => A)}
    (hv : V ≤ W) (hl : Read.tap (up d) (fun _ => f) ≤ W)
    (hp : Read.tap (up T) (fun _ x => (e (f x)).1) ≤ W) :
    (V ⊔ Read.tap (up T) (fun _ => f)).UB W
      (Asymptotic.const u (J.mass * (T-d) * log (Nat.card R))) := by
  let g := fun x => (e (f x)).2
  let U : Read L (fun _ => A) := Read.tap (up T) (fun _ => g)
  have h₀ : Read.tap (up d) (fun _ => g) ≤ W := by
    refine Read.le_iff.mpr fun Y z h => ?_
    have h' := World.sees_tap.mp (h.mono hl)
    exact World.sees_tap.mpr ⟨h'.1,h'.2.map (fun _ t => (e t).2)⟩
  have h₁ : Read.tap (up T) (fun _ => f) ≤ W ⊔ U := by
    refine Read.le_iff.mpr fun Y z h => ?_
    obtain ⟨hW,hU⟩ := World.sees_sup.mp h
    have hz := (World.sees_tap.mp (hW.mono hp)).2
    have hy := (World.sees_tap.mp hU).2
    refine World.sees_tap.mpr ⟨hW.assigns,?_⟩
    exact (hz.pair hy).of_factors (.of_forall fun i y z h => e.injective h)
  exact ((tap_raise (hf.post (fun t => (e t).2)) hd).sup_left W).mono
    (sup_le (hv.trans le_sup_left) h₁) (sup_le le_rfl h₀)


end
end Erdos137.Scalar.Frame.Cold.Prior
