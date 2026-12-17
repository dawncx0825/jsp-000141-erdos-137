import ScalarFramePriorRecover

namespace Erdos137.Scalar.Frame.Cold.Prior
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Real
open scoped Classical BigOperators
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {X Q P R : Type} [Finite X] [Nonempty X] {A : Env X}
  {J : Sector} {f : X → Q} {d T : ℝ}


theorem coarse [Finite Q] [Finite P] [Finite R] (e : Q ≃ P × R)
    (hf : A.Typed J f) (hd : d ≤ T) {V W : Read L (fun _ => A)}
    (hv : V ≤ W) (hl : Read.tap (up d) (fun _ => f) ≤ W)
    (hp : Read.tap (up T) (fun _ x => (e (f x)).1) ≤ W)
    (B : Asymptotic u)
    (h : B + Asymptotic.const u (J.mass * T * log (Nat.card Q)) ≤
      (V ⊔ Read.tap (up T) (fun _ => f)).cost) :
    B + Asymptotic.const u (J.mass * (d * log (Nat.card Q) +
      (T-d) * log (Nat.card P))) ≤ W.cost := by
  have hq : Nonempty Q := Nonempty.map f inferInstance
  have hp' : Nonempty P := Nonempty.map (fun q => (e q).1) hq
  have hr' : Nonempty R := Nonempty.map (fun q => (e q).2) hq
  have he : log (Nat.card Q) = log (Nat.card P) + log (Nat.card R) := by
    rw [Nat.card_congr e,Nat.card_prod,Nat.cast_mul,log_mul (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
      (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
  have hh := h.trans (recover e hf hd hv hl hp).cost
  have hi : J.mass*T*log (Nat.card Q) = J.mass * (d * log (Nat.card Q) +
      (T-d) * log (Nat.card P)) + J.mass*(T-d)*log (Nat.card R) := by
    rw [he]; ring
  rw [hi,map_add,← add_assoc] at hh
  exact le_of_add_le_add_right hh

theorem literal [Finite Q] [Finite P] [Finite R] (e : Q ≃ P × R)
    {Y : Type} {x : X → Y} (g : Y → Q)
    (hf : A.Typed J (g ∘ x)) (hd : d ≤ T) (V : Read L (fun _ => A))
    (B : Asymptotic u)
    (h : B + Asymptotic.const u (J.mass * T * log (Nat.card Q)) ≤
      (V ⊔ Read.tap (up T) (fun _ => g ∘ x)).cost) :
    B + Asymptotic.const u (J.mass * (d * log (Nat.card Q) +
      (T-d) * log (Nat.card P))) ≤
      (V ⊔ Read.tap (up d) (fun _ => x) ⊔
        Read.tap (up T) (fun _ y => (e (g (x y))).1)).cost := by
  refine coarse e hf hd (le_sup_left.trans le_sup_left) ?_ le_sup_right B h
  refine le_trans ?_ (le_sup_right.trans le_sup_left)
  exact Read.le_iff.mpr fun W z hz => World.sees_tap.mpr
    ⟨hz.assigns,(World.sees_tap.mp hz).2.map (fun _ => g)⟩


end
end Erdos137.Scalar.Frame.Cold.Prior
