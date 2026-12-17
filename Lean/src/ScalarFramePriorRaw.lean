import ScalarFramePriorSegre
namespace Erdos137.Scalar.Frame.Cold.Prior
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter
open Real (log sqrt)
open scoped Classical BigOperators
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {X Y Z : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
  [Finite Z] [Nonempty Z] {A : Env X} {B : Env Y} {C : Env Z}

  {F : Type} [Field F] [Finite F] {n : ℕ} {t : ℝ}

  {x : X → Fin n → F} {y : Y → Fin n → F} (a : Angle)

def mass (I : Sector) (n : ℕ) (F : Type) [Finite F] (t : ℝ) :=
  I.mass * t * log (Nat.card (Fin n → F))

def fall (a : Angle) (n : ℕ) (F : Type) [Finite F] (t : ℝ) :=
  t * a.ω * log (Nat.card F) * (2*(n:ℝ)*(10*a.η) + sqrt (2*(n:ℝ)))

omit [Field F] in
theorem mass_def (I : Sector) :
    mass I n F t = I.mass * t * (n * log (Nat.card F)) := by
  rw [mass,Nat.card_fun,Nat.card_fin,Nat.cast_pow,Real.log_pow]

theorem raw_fresh (sat : Segre.Saturated L) (ht : 0 ≤ t) :
    Asymptotic.const u (mass a.mid (2*n) F t - fall a n F t) ≤
      (fresh L a t (convolve (F:=F) (n:=n))).cost := by
  refine le_trans ?_ ((sat a n F t ht).trans (segre_le a n F))
  rw [Asymptotic.const_le, mass_def,fall,a.mass_mid]
  push_cast
  exact (by ring : _ = _).le

def Adequate (U : Read L (fun _ => A)) (x : X → Fin n → F) (I : Sector)
    (t b err : ℝ) :=
  Asymptotic.const u (b + mass I n F t - err) ≤ (U ⊔ named A x t).cost

theorem raw_gate (sat : Segre.Saturated L) (ht : 0 ≤ t)
    (hx : A.Typed a.left x) (hy : B.Typed a.right y)
    {U : Read L (fun _ => A)} {V : Read L (fun _ => B)} {b c e d : ℝ}
    (hl : Adequate U x a.left (3*t) b e) (hr : Adequate V y a.right (3*t) c d) :
    Asymptotic.const u (b + c + mass a.mid (2*n) F t - (e+d+fall a n F t)) ≤
      (jointGate U V a.all a.mid t convolve x y).cost := by
  have h := (add_le_add (add_le_add (raw_fresh (F:=F) (n:=n) a sat ht) hl) hr).trans
    (both convolve a ht hx hy convolve_right convolve_left U V)
  unfold mass at *
  rw [a.mass_left,a.mass_right] at h
  rw [← add_le_add_iff_right (Asymptotic.const u (a.ω*(3*t)*log (Nat.card (Fin n → F)))),
     ← add_le_add_iff_right (Asymptotic.const u (a.ω*(3*t)*log (Nat.card (Fin n → F))))]
  refine le_trans ?_ h
  simp only [← map_add,Asymptotic.const_le]
  exact (by ring : _ = _).le

end
end Erdos137.Scalar.Frame.Cold.Prior
