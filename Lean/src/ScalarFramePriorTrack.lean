import ScalarFramePriorRestore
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

variable {I : Type} [Fintype I] {Y : Type} [Finite Y] [Nonempty Y] {N : Env Y}

def mark (hx : A.Typed J x) (D : Band) (t : ℝ) := Test.win (Win.marker J x hx) D t

theorem mark_seen (hx : A.Typed J x) (hz : W.Sees ((mark hx D t).read L) z) :
    L.RealizesProfile W (.full J) (D.up 0 t) (fun i w => x (z i w)) := by
  rw [mark,Test.read_win,Win.slope_one (w:=Win.marker _ _ _) rfl,Win.sees_read,
    Band.lid_zero] at hz
  exact hz.2

structure Track (K : Type) [Field K] {X : Type} (A : Env X) where
  sector : Sector
  x : X → 𝓞 K
  typed : A.Typed sector x
  band : Band
  height : ℝ
  mult : 𝓞 K
  ne : mult ≠ 0

namespace Track
variable (u : Track K A)
def old := mark u.typed u.band u.height
def loss (v : FinPlace K) (κ : ℝ) := u.sector.mass * (tilt v κ u.mult * u.band.width)
def lowered (L : ScaledModel v κ) :=
  (Win.marker u.sector u.x u.typed).read L u.band u.height (-(tilt v κ u.mult))

theorem back [L.WindowLaws] :
    (u.old.read L).UB (u.lowered L) (Asymptotic.const L.U (u.loss v κ)) := by
  rw [old,mark,Test.read_win,Win.slope_one (w:=Win.marker _ _ _) rfl]
  exact restore_fee _ u.ne

structure Extension (N : Env Y) where
  y : X × Y → 𝓞 K
  typed : (A.prod N).Typed u.sector y
  patch : Y → 𝓞 K
  change : ∀ t, y t - u.mult * u.x t.1 = patch t.2

variable {u} (q : u.Extension N)
def Extension.new := mark q.typed u.band u.height

set_option maxHeartbeats 440000 in
theorem Extension.seen [L.WindowLaws] {w : W.Val (fun _ => X × Y)}
    (hs : W.Sees (q.new.read L) w) (hd : W.At (up u.height) (fun i z => q.patch (w i z).2)) :
    W.Sees (u.lowered L) (fun i z => (w i z).1) := by
  have hy := mark_seen q.typed hs
  refine Win.sees_read.mpr ⟨hs.assigns.map (.of_forall fun _ => Env.local_fst),?_⟩
  refine restore_profile (x:=fun i z => u.x (w i z).1) u.ne hy ?_
  simp only [q.change]
  have hδ : (A.prod N).Typed u.sector (fun r => q.patch r.2) := by
    intro s t h
    exact (q.change s).symm.trans ((congrArg₂ (·-·) (q.typed h)
      (congrArg (u.mult * ·) (u.typed h.1))).trans (q.change t))
  exact World.hasTapMod_of_at (x:=fun i z => q.patch (w i z).2) (hs.assigns.typed (.of_forall fun _ => hδ))
    (hs.assigns.zero.map (fun _ r => q.patch r.2)) hd (by simp)
end Track

end
end Erdos137.Scalar.Frame.Cold.Prior
