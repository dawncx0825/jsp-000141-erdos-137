import GeomAsyncRows
import GeomOrdinary

noncomputable section
namespace Erdos137.Relative.Multiplex.Bracket
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone Sensor WindowPrice ProbeCalculus Profile Asymptotic Filter Finset Cascade
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : Mux.Schedule P v κ} {T : ℝ} (R : S.Run T L)
  [Fintype J] [Fintype D] [Finite X] [Nonempty X]

theorem staggered [L.WindowLaws] [Bose] (W : Read L.series R.env)
    {δ : ℝ} (hW : W.UB (cap R) (const L.U δ)) {y : Signal R} {I : Type} [Fintype I] (f : I → D)
    {n m : ℕ} {B u ε : ℝ} (start : I → ℕ) (c : Sector)
    (z : I → Column (n+1) 0 u B) (x : I → ℕ → signal L R.Data)
    (hx : ∀ j, j ≤ n → typed R.env (.full c) (fun i => x i j))
    (htail : layer R.env (.full c) 0 (fun i => (z i).G n) (fun i => x i n) ≤ W)
    (last : ∀ i, start i + n ≤ m)
    (step : ∀ q < m, Async.Step start W (.full c) z x q)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hb : 0 ≤ B)
    (hp : ∀ i, 0 < (z i).d 0 + (z i).δ 0)
    (h : ∀ i, (z i).H * (z i).r₀ ≤ (z i).d 0 + (z i).δ 0)
    (hh : ∀ i, (z i).H = Mux.height S.h T)
    (w : I → ∀ j, R.Data j → L.B) (g : I → L.I → L.B)
    (hg : ∀ i, ∀ᶠ k in L.u, (L.lab k).av (g i k) =
      Real.exp (-(((z i).d 0 + (z i).δ 0) / L.b k)))
    (hw : ∀ i, ∀ᶠ j in L.U, (R.env j).Typed c (w i j) ∧
      ∀ r, w i j r ∈ (L.lab j.1).S j.2 ∧ L.red j (w i j r) = x i 0 j r)
    (hy : ∀ i, ∀ᶠ j in L.U, (fun r => g i j.1 * w i j r) = y (f i) j.1)
    (ht : ∀ i, toll L c (z i).base ≤ excess R (f i))
    (he : ∑ i, (4*((n+1 : ℕ):ℝ)*B*u -
      c.mass * (∑ j ∈ range (n+1), (z i).δ j / (z i).l j)) ≤ ε) :
    Packet R y f (ε + δ) := by
  have hl := realizes_layer z hp h hh (hx 0 (by omega)) w g hg hw
  refine ⟨_,hl.congr ?_,((Async.transport_rows start W (.full c) z x hx last step htail hu hu' hb).trans hW).weaken ?_⟩
  · filter_upwards [eventually_all.mpr hy] with j hj
    simp_rw [hj]
  · rw [sum_add_distrib,← map_sum,add_assoc,map_add (const L.U) ε δ]
    exact add_le_add (sum_le_sum (fun i _ => ht i))
      (add_le_add (const_le.mpr he) le_rfl)

end Erdos137.Relative.Multiplex.Bracket
#print axioms Erdos137.Relative.Multiplex.Bracket.staggered
