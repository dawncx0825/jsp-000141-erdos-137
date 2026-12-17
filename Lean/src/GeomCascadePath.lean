import GeomCascadeRows

/- The local perturbation estimate for a common sector. The step data
   are separate coefficients and scores in the zoomed valuation, with
   no price bound assumed for a matrix multiplication. -/
noncomputable section
namespace Erdos137.Relative.Cascade
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone ProbeCalculus Profile Filter Finset Sensor
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
  {L : ScaledModel v κ} {X : L.ι → Type}
  [∀ k, Finite (X k)] [∀ k, Nonempty (X k)]
  {A : ∀ k, Env (X k)} {n : ℕ} {I : Type} [Fintype I]
  {a B u : ℝ} {c : Cut}

structure Edge (R : Read L.series A) (c : Cut) (a : ℝ) (F G H : I → ℝ → ℝ)
    (x z : I → signal L X) where
  y : I → signal L X
  ok : typed A c y
  localInput : layer A c a H y ≤ R
  J : I → I → Type
  [fin : ∀ i k, Fintype (J i k)]
  m : ∀ i k, J i k → ∀ j, L.R j
  s : ∀ i k, J i k → ℝ
  val : ∀ i k t, L.Val (m i k t) (s i k t)
  score : ∀ i k t r, 0 < r → H i r - s i k t / r ≤ max (F k r) (G k r)
  update : ∀ i, ∀ᶠ j in L.U, ∀ w, z i j w = y i j w + ∑ k, ∑ t, m i k t j * x k j w

attribute [local instance] Edge.fin

set_option maxHeartbeats 900000 in
theorem path [L.WindowLaws] [Bose] (R : Read L.series A) (c : Cut)
    (z : I → Column (n+1) a u B) (x : I → ℕ → signal L X)
    (hx : ∀ j, j ≤ n → typed A c (fun i => x i j))
    (htail : layer A c a (fun i => (z i).G n) (fun i => x i n) ≤ R)
    (step : ∀ j, j < n → Edge R c a (fun i => (z i).F (j+1)) (fun i => (z i).G (j+1))
      (fun i => (z i).G j) (fun i => x i (j+1)) (fun i => x i j))
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hb : 0 ≤ B) :
    (layer A c a (fun i => (z i).F 0) (fun i => x i 0)).UB R
      (∑ i, (toll L c.J (z i).base + Asymptotic.const L.U
        (4*((n+1 : ℕ):ℝ)*B*u - c.J.mass *
          (∑ j ∈ range (n+1), (z i).δ j / (z i).l j)))) := by
  let F (i) := (z i).F
  let G (i) := (z i).G
  let D : ℕ → Read L.series A := fun j => match j with
    | 0 => requests (fun _ => c) a F x 0
    | k+1 => R ⊔ requests (fun _ => c) a G x k
  have hg (j) (_ : j < n+1) : requests (fun _ => c) a G x j ≤ D (j+1) := le_sup_right
  have hf (j) (hj : j < n+1) :
      D j ≤ D (j+1) ⊔ requests (fun _ => c) a F x j := by
    cases j with
    | zero => exact le_sup_right
    | succ j =>
      let e := step j (by omega)
      have h := rows (hx (j+1) (by omega)) e.ok (hx j (by omega))
        (fun i => (z i).radial_F (j+1) hj) (fun i => (z i).available (j+1) hj)
        (fun i => (z i).available j (by omega)) e.localInput e.m e.s e.val e.score e.update
      exact sup_le (le_sup_left.trans le_sup_left) h
  have h := transport D (fun _ => c) a F G x (fun i j hj => hx j (by omega) i)
    hg hf (fun i => (z i).radial_F) (fun i => (z i).available)
    (fun i => (z i).base) (fun i => (z i).radial_base) (fun i => (z i).l)
    (fun i => (z i).δ) (fun i => (z i).positive) hu hb (fun i => (z i).bound hu hu' hb)
  exact h.mono le_rfl (sup_le le_rfl htail)

end Erdos137.Relative.Cascade
#print axioms Erdos137.Relative.Cascade.path
