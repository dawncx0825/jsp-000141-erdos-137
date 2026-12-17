import GeomCascadeScore
import GeomCascadePower

/- Perturbed power body, full sector. The extra readings and the
   signal/noise taps may be shared with any previously attached body. -/
noncomputable section
namespace Erdos137.Relative.Cascade
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone ProbeCalculus Profile Filter Finset Sensor
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
  {L : ScaledModel v κ} {X : L.ι → Type}
  [∀ k, Finite (X k)] [∀ k, Nonempty (X k)]
  {A : ∀ k, Env (X k)} {n : ℕ} {I : Type} [Fintype I]
  {B u a : ℝ} {c : Sector}

def Edge.of_order {j : ℕ} {z : I → Column n a u B} (o : Order z j)
    {R : Read L.series A} {cut : Cut} {x w : I → signal L X}
    (y : I → signal L X) (ok : typed A cut y)
    (localInput : layer A cut a (fun i => (z i).G j) y ≤ R)
    {J : I → I → Type} [∀ i k, Fintype (J i k)]
    (m : ∀ i k, J i k → ∀ t, L.R t) (s : ∀ i k, J i k → ℝ)
    (val : ∀ i k t, L.Val (m i k t) (s i k t))
    (diag : ∀ i k t, k = i → D (z k) (j+1) ≤ s i k t)
    (off : ∀ i k t, k ≠ i →
      max (D (z i) (j+1)) (D (z k) (j+1)) - o.R ≤ s i k t)
    (update : ∀ i, ∀ᶠ b in L.U, ∀ t, w i b t = y i b t + ∑ k, ∑ q, m i k q b * x k b t) :
    Edge R cut a (fun i => (z i).F (j+1)) (fun i => (z i).G (j+1))
      (fun i => (z i).G j) x w where
  y := y
  ok := ok
  localInput := localInput
  J := J
  m := m
  s := s
  val := val
  score i k t := o.score i k (val i k t).nonneg (diag i k t) (off i k t)
  update := update

set_option maxHeartbeats 1200000 in
theorem power_bound [L.WindowLaws] [Bose] (R Q : Read L.series A)
    {base : ∀ j, Body (L.series.lab j) (X j)} (hQ : Q.Realizes base)
    (z : I → Column (n+1) 0 u B) (x : I → ℕ → signal L X)
    (hx : ∀ j, j ≤ n → typed A (.full c) (fun i => x i j))
    (htail : layer A (.full c) 0 (fun i => (z i).G n) (fun i => x i n) ≤ R)
    (step : ∀ j, j < n → Edge R (.full c) 0 (fun i => (z i).F (j+1)) (fun i => (z i).G (j+1))
      (fun i => (z i).G j) (fun i => x i (j+1)) (fun i => x i j))
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hb : 0 ≤ B)
    (hp : ∀ i, 0 < D (z i) 0) (h : ∀ i, (z i).H * (z i).r₀ ≤ D (z i) 0)
    {H : ℝ} (hh : ∀ i, (z i).H = H)
    (y : I → ∀ j, X j → L.B) (g : I → L.I → L.B)
    (hg : ∀ i, ∀ᶠ k in L.u, (L.lab k).av (g i k) = Real.exp (-(D (z i) 0 / L.b k)))
    (hy : ∀ i, ∀ᶠ j in L.U, (A j).Typed c (y i j) ∧
      ∀ w, y i j w ∈ (L.lab j.1).S j.2 ∧ L.red j (y i j w) = x i 0 j w) :
    Asymptotic.mk L.U (fun j => (Body.tap (L.series.lab j) 0 id +
      (base j + (∑ i, Leg.power (L.series.lab j)
        (fun w => g i j.1 * y i j w)).atSite (up H))).cost (A j)) ≤
    (Q ⊔ R).cost + ∑ i, (toll L c (z i).base + Asymptotic.const L.U
      (4*((n+1 : ℕ):ℝ)*B*u - c.mass * (∑ j ∈ range (n+1), (z i).δ j / (z i).l j))) := by
  have hbody := realizes_layer z hp h hh (hx 0 (by omega)) y g hg hy
  have hread := path R (.full c) z x hx htail step hu hu' hb
  exact (hQ.sup hbody).cost.symm.le.trans (hread.sup_left Q).cost

end Erdos137.Relative.Cascade
#print axioms Erdos137.Relative.Cascade.power_bound
#print axioms Erdos137.Relative.Cascade.Edge.of_order
