import GeomSweepContinuity

noncomputable section
namespace Erdos137.Relative.Multiplex.Gather
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone Sensor WindowPrice WindowPrice.Mux Finset Hermite NumberField Clock
open scoped Classical BigOperators
attribute [local instance] seedFinite signalFinite noiseFinite
variable {E X D : Type} [Field E] [NumberField E] {A : Env X}
  (G : Joint.Plan E A) [Fintype D] [DecidableEq D] (P : Mux E A Unit D 1)
  (g : Factor) {n : ℕ} (m : Mark G) {κ : ℝ} (hk : 0 < κ)
  [Fintype X] [Nonempty X] (v : InfinitePlace E)
  (a : disk G P g m hk v n)
open Filter Topology

variable {α : Type} {l : Filter α} {A' : α → disk G P g m hk v n}
    {Z : α → FrameZ G (D := D) m n}

omit [Nonempty X] [Fintype X] in
theorem limit_close {x y : α → ℂ} {X : ℂ} {e M : α → ℝ} {c : ℝ}
    (hy : Tendsto y l (𝓝 X)) (he : Tendsto e l (𝓝 0)) (hM : Tendsto M l (𝓝 c))
    (h : ∀ t, ‖x t - y t‖ ≤ e t * M t) : Tendsto x l (𝓝 X) := by
  have hr := he.mul hM
  rw [zero_mul] at hr
  have hh : Tendsto (fun t => dist (x t) (y t)) l (𝓝 0) := by
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr
      (fun _ => dist_nonneg) (fun t => by rw [dist_eq_norm]; exact h t)
  exact (tendsto_iff_of_dist hh).mpr hy

structure Tracks (l : Filter α) (R : α → Tape (pin G D m) n) : Prop where
  step : ∀ (q : ℕ) (u x : Vec (Edge G (D := D) m n q)),
    Tendsto (fun t => (R t).src q) l (𝓝 u) →
    Tendsto (fun t => (R t).next q) l (𝓝 x) →
    (∀ i : Edge G (D := D) m n q, Tendsto (fun t => (R t).slot i.val.1 i.val.2.val) l
      (𝓝 (idealMove G P g m hk v a q u x i))) ∧
    (∀ p : Selected (pin G D m) n, q < beginAt (pin G D m) p →
      Tendsto (fun t => (R t).extra q p) l (𝓝 (idealAdd G P g m hk v a q u x p)))

theorem fits_tracks {R : α → Tape (pin G D m) n} {d : α → ℕ} {e : α → ℝ}
    (ha : Tendsto A' l (𝓝 a)) (hz : ∀ q, Tendsto (fun t => Z t q) l
      (𝓝 (fixedZ G P g m hk v a q))) (hd : Tendsto d l atTop) (he : Tendsto e l (𝓝 0))
    (hR : ∀ t, Fits G P g m hk v (A' t) (R t) (Z t) (d t) (e t)) :
    Tracks G P g m hk v a l R where
  step q u x hu hx := by
    obtain ⟨c,hc⟩ := limit_mass hu hx
    refine ⟨fun i => ?_,fun i hi => ?_⟩
    · exact limit_close (tendsto_pi_nhds.mp
        (limit_active G P g m hk v a ha q (hz q) hu hx hd) i) he hc
        (fun t => (hR t).active q i)
    exact limit_close (limit_idle G P g m hk v a ha q (hz q) hu hx hd i) he hc
      (fun t => (hR t).idle q i hi)

theorem ideal_tracks {R : α → Tape (pin G D m) n}
    (ha : Tendsto A' l (𝓝 a))
    (hm : ∀ t q (i : Edge G (D := D) m n q), (R t).slot i.val.1 i.val.2.val =
      idealMove G P g m hk v (A' t) q ((R t).src q) ((R t).next q) i)
    (he : ∀ t q p, (R t).extra q p =
      idealAdd G P g m hk v (A' t) q ((R t).src q) ((R t).next q) p) :
    Tracks G P g m hk v a l R where
  step q u x hu hx := by
    have hz := limit_fixed G P g m hk v a ha q
    have hi := limit_incoming G P g m hk v a ha q hz
    have hh := limit_load G P g m hk v q hu
    have hs : Tendsto (fun t => idealSol G P g m hk v (A' t) q ((R t).src q) ((R t).next q)) l
        (𝓝 (idealSol G P g m hk v a q u x)) :=
      (liveNode G (D := D) m hk v n q).solve_converges (incoming_strict G P g m hk v a q)
        hi (((limit_feed G P g m hk v a ha q hx).add hh).add (limit_run hi (limit_bar hh)))
        (fun t => incoming_strict G P g m hk v (A' t) q)
    constructor
    · intro i
      simp only [hm]
      exact tendsto_pi_nhds.mp (limit_run (tendsto_const_nhds
        (x := rightMat G P g m hk v n q)) hs) i
    intro p _
    simp only [he]
    have ht := (limit_bar hh).sub (limit_run
      (tendsto_const_nhds (x := (liveNode G (D := D) m hk v n q).C)) hs)
    exact tendsto_finsetSum _ fun k _ =>
      (((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hz p) k.val.1)).mul
        (limit_blade G P g m hk v a ha q k)).mul (tendsto_pi_nhds.mp ht k)


end Erdos137.Relative.Multiplex.Gather
#print axioms Erdos137.Relative.Multiplex.Gather.ideal_tracks
#print axioms Erdos137.Relative.Multiplex.Gather.fits_tracks
