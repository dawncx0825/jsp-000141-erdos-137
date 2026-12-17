import ScalarFramePriorFragment
import OAI.NumberTheory.Beal.WindowPrice.Price
import OAI.NumberTheory.Beal.Segre
namespace Erdos137.Scalar.Frame.Cold.Prior
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter
open Real (log sqrt)
open scoped Classical BigOperators
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K}
  {κ : ℝ} {L : ScaledModel v κ}
  {X Y Z : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
  [Finite Z] [Nonempty Z] {A : Env X} {B : Env Y} {C : Env Z}

  {F : Type} [Field F] [Finite F] {n : ℕ} {t : ℝ}


  {I : Sector} {b e : ℝ}

inductive RingTree (L : ScaledModel v κ) (F : Type) [Field F] [Finite F] :
    ∀ {n : ℕ} {X : Type} [Finite X] [Nonempty X] {A : Env X},
      Read L.series (fun _ => A) → (X → Fin n → F) → Sector → ℝ → ℝ → ℝ → Prop where
  | seed {n : ℕ} (I : Sector) (t : ℝ) (ht : 0 ≤ t) :
      RingTree L F (⊥ : Read L.series (fun _ => Env.atom I (Fin n → F))) id I t 0 0
  | gate {n : ℕ} {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
      {A : Env X} {B : Env Y} {x : X → Fin n → F} {y : Y → Fin n → F}
      {U : Read L.series (fun _ => A)} {V : Read L.series (fun _ => B)}
      {b c e d t : ℝ} (a : Angle) (P : Shadow.Stage K (A.prod B)) (z : P.Y → Fin (2*n) → F)
      (ht : 0 ≤ t) (hx : A.Typed a.left x) (hy : B.Typed a.right y)
      (hz : P.env.Typed a.mid z) (hg : Fragment a P z L x y t)
      (hl : RingTree L F U x a.left (3*t) b e) (hr : RingTree L F V y a.right (3*t) c d) :
      RingTree L F (background P U V) z a.mid t (b+c+P.base) (e+d+fall a n F t)

theorem RingTree.enough {U : Read L.series (fun _ => A)} {x : X → Fin n → F}
    (sat : Segre.Saturated L.series) (h : RingTree L F U x I t b e) :
    Adequate U x I t b e := by
  induction h with
  | seed I t ht =>
    unfold Adequate named mass
    rw [bot_sup_eq,Read.cost_tap_id_atom_up ht,zero_add,sub_zero]
  | gate a P z ht hx hy hz hg _ _ il ir =>
    exact inherited a P z _ _ sat ht hx hy hz hg il ir

open Profile
theorem field_price [Profiles] [Bose] [Degree.SegreTheory] (B : WindowPrice.System K)
    {x : X → Fin n → F} (V S : Test K A)
    (h : ∀ L : ScaledModel B.v₀ 0, RingTree L F (V.read L) x I t b e)
    (hs : ∀ L : ScaledModel B.v₀ 0, V.read L ⊔ named A x t ≤ S.read L) :
    b + mass I n F t - e ≤ B.C.cost S := by
  refine B.C_transfer'.le (.const _) (.cost _) ?_
  rintro ⟨L,hL⟩
  change _ ≤ L.testPrice.cost S
  rw [← Asymptotic.const_le (u:=L.U),L.const_testPrice]
  exact ((h L).enough (Segre.saturated B L hL)).trans (Read.cost_mono (hs L))

end
end Erdos137.Scalar.Frame.Cold.Prior
