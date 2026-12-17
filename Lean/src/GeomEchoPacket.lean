import GeomEchoRead

/- Apply the retained readings to the actual final head, after all
   changes from lower layers. The amount charged does not increase. -/
noncomputable section
namespace Erdos137.Relative.Multiplex.Bracket.Group
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone Sensor WindowPrice ProbeCalculus Profile Asymptotic Filter Finset Cascade Prelude
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : Mux.Schedule P v κ} {T : ℝ} (R : S.Run T L)
  [Fintype J] [Fintype D] [Finite X] [Nonempty X]
  {I : Type} [Fintype I] {u B r₀ : ℝ} {c : Sector}
  (G : Group S T u B r₀ c I)

theorem exists_bank (V : Read L.series R.env) (x : I → ℕ → signal L R.Data) :
    ∃ W, Async.Bank V W (.full c) G.col x := by
  let F (j : ℕ) := layer R.env (.full c) 0 (fun i => (G.col i).F j) (fun i => x i j)
  let H (j : ℕ) := layer R.env (.full c) 0 (fun i => (G.col i).G j) (fun i => x i j)
  let J := (range (N+2)).sup fun j => F j ⊔ H j
  have hj j (h : j < N+2) : F j ⊔ H j ≤ J := le_sup (f := fun j => F j ⊔ H j) (mem_range.mpr h)
  refine ⟨V ⊔ J,le_sup_left,?_,?_⟩
  · intro i j h
    exact le_sup_of_le_right ((Finset.le_sup
      (f := fun i => (L.view (.full c) .id 0 ((G.col i).G j)).read (x i j))
      (mem_univ i)).trans (le_sup_right.trans (hj j (Nat.lt_succ_of_le h))))
  intro i j h
  exact le_sup_of_le_right ((Finset.le_sup
    (f := fun i => (L.view (.full c) .id 0 ((G.col i).F (j+1))).read (x i (j+1)))
    (mem_univ i)).trans (le_sup_left.trans (hj _ (Nat.succ_lt_succ h))))

set_option maxHeartbeats 1000000 in
theorem echo_packet [L.WindowLaws] [Bose] [Profiles]
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hb : 0 ≤ B)
    (y : Signal R) {m : ℕ} (start : I → ℕ)
    (x : I → ℕ → signal L R.Data) (last : ∀ i, start i + (N+1) ≤ m)
    (step : ∀ V, G.Reads R V → ∀ q < m, Async.Step start V (.full c) G.col x q)
    (endpt : ∀ i, ∀ᶠ b in L.U, G.localSignal R i (N+1) b = x i (N+1) b)
    (w : I → Lift L R.Data) (g : I → L.I → L.B)
    (hg : ∀ i, ∀ᶠ k in L.u, (L.lab k).av (g i k) =
      Real.exp (-(((G.col i).d 0 + (G.col i).δ 0) / L.b k)))
    (hw : ∀ V, G.Reads R V → ∀ W, Async.Bank V W (.full c) G.col x →
      ∀ i, Fed R W c ((G.col i).G 0) (w i))
    (hy : ∀ i, ∀ᶠ j in L.U, (fun r => g i j.1 * w i j r) = y (G.f i) j.1) :
    Packet R y G.f (G.error + G.charge) := by
  obtain ⟨V,hv,h⟩ := G.reads R
  have ht (i : I) := (h.input i (N+1) le_rfl).congr (endpt i)
  have hx := Async.typed_path start G.col x last (step V h) (fun i => (ht i).typed)
  have hh (i : I) : (G.col i).H * (G.col i).r₀ ≤ (G.col i).d 0 + (G.col i).δ 0 :=
    ((G.b i).fit (G.late i)).head (G.start i) (G.base i)
  have hp (i : I) : 0 < (G.col i).d 0 + (G.col i).δ 0 := by
    have ht' : 0 < T := by linarith only [(G.late i).late,start_pos P (G.f i)]
    exact (mul_pos (sq_pos_of_pos ht') (G.b i).positive).trans_le (hh i)
  let t i := Bracket.image R (w i)
  obtain ⟨W,hW⟩ := G.exists_bank R V x
  have he := hw V h W hW
  have tz : typed R.env (.full c) t := fun i => (he i).covered.typed
  have hl := realizes_layer (H := Mux.height S.h T) G.col hp hh (fun i => by rw [G.norm,Mux.height,one_mul]; rfl)
    tz w g hg (fun i => (he i).clean.mono fun _ hi => ⟨hi.1,fun r => ⟨hi.2 r,rfl⟩⟩)
  have hm := Async.reprice start V (.full c) G.col x hx last (step V h) (Fund.layer_le ht)
    hu hu' hb t tz (fun W hW => Fund.layer_le fun i => (hw V h W hW i).covered)
  refine ⟨_,hl.congr ?_,(hm.trans hv).weaken ?_⟩
  · filter_upwards [eventually_all.mpr hy] with j hj
    simp_rw [hj]
  · rw [sum_add_distrib,← map_sum,add_assoc,map_add (const L.U) G.error G.charge]
    exact add_le_add (sum_le_sum (fun i _ => G.paid R i)) le_rfl

end Erdos137.Relative.Multiplex.Bracket.Group
#print axioms Erdos137.Relative.Multiplex.Bracket.Group.echo_packet
