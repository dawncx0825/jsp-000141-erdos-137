import GeomSweepAttempt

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
open Filter Topology

namespace Attempt
variable {G P g m hk v}
   {α : Type} (l : Ultrafilter α) (Y : α → Attempt G P g m hk v n)

theorem src_limits (q : ℕ) :
    TriLimit l (fun t => (Y t).raw.src q) (fun t => (Y t).center.src q)
      (fun t => (Y t).ideal.src q) := by
  refine TriLimit.pi fun i => ?_
  obtain ⟨B,hB⟩ := obs_bound G P g m v i
  obtain ⟨C,hC⟩ := center_bounded (P := P) (g := g) (hk := hk) (v := v) i
  obtain ⟨x,hx⟩ := bounded_limit l (fun t => (Y t).ideal.src q i) B
    (fun t => hB (Y t).tests)
  obtain ⟨y,hy⟩ := bounded_limit l (fun t => (Y t).center.src q i) C
    (fun t => hC (Y t))
  refine ⟨x+y,y,?_,hy,by rwa [add_sub_cancel_right]⟩
  apply (hx.add hy).congr
  exact fun t => by rw [ideal_src,Pi.sub_apply,sub_add_cancel]

theorem end_limits (p : Selected (pin G D m) n) :
    TriLimit l (fun t => (Y t).raw.slot p (n+2)) (fun t => (Y t).center.slot p (n+2))
      (fun t => (Y t).ideal.slot p (n+2)) := by
  obtain ⟨u,hu⟩ := bounded_limit l (fun t => (Y t).raw.slot p (n+2)) 1
    (fun t => by rw [raw_end,Device.lastValue,Seed.norm_embedding_value])
  refine ⟨u,0,hu,?_,?_⟩
  · simp only [center_end]; exact tendsto_const_nhds
  simp only [ideal_end,sub_zero]; exact hu

variable {a : disk G P g m hk v n}
  (ha : Tendsto (fun t => (Y t).a) l (𝓝 a))
  (hd : Tendsto (fun t => (Y t).d) l atTop) (he : Tendsto (fun t => (Y t).e) l (𝓝 0))

include ha he in
theorem cov_limits (q : ℕ) :
    Tendsto (fun t => (Y t).Z q) l (𝓝 (fixedZ G P g m hk v a q)) := by
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  exact limit_close (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp
    (limit_fixed G P g m hk v a ha q) i) j) he (tendsto_const_nhds (x := 1))
    fun t => by rw [mul_one]; exact (Y t).close _ _ _

include he in
theorem warp_limit : Tendsto (fun t => 1-(Y t).z) l (𝓝 1) := by
  have h : Tendsto (fun t => (Y t).z) l (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
      (fun _ => norm_nonneg _) (fun t => (Y t).small)
  simpa only [sub_zero] using h.const_sub 1

include ha he in
theorem outZ_limit :
    Tendsto (fun t => (Y t).resultZ) l (𝓝 (fixed G P g m hk v a 0).Z) := by
  have h : Tendsto (fun t => (Y t).outZ) l (𝓝 (fixed G P g m hk v a 0).Z) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    exact limit_close (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp
      (((fixed_cont G P g m hk v 0).tendsto a).comp ha) i) j) he (tendsto_const_nhds (x := 1))
      fun t => by rw [mul_one]; exact (Y t).endClose _ _
  simpa only [one_smul,resultZ] using (warp_limit l Y he).smul h

include ha hd he in
theorem out_limit :
    ∃ u, Tendsto (fun t => (Y t).result) l (𝓝 u) ∧
      Tendsto (fun t => (Y t).ideal.output) l (𝓝 u) := by
  have hz := cov_limits l Y ha he
  have hr := fits_tracks G P g m hk v a ha hz hd he (R := fun t => (Y t).raw)
    (fun t => (Y t).hraw)
  have hs := fits_tracks G P g m hk v a ha hz hd he (R := fun t => (Y t).center)
    (fun t => (Y t).hcenter)
  have hw : Tracks G P g m hk v a l (fun t => (Y t).ideal) :=
    ideal_tracks G P g m hk v a ha
      (fun t q => ideal_step G P g m hk v (Y t).a q (Y t).tests.2.1.val (Y t).tests.1 (Y t).tests.2.2)
      (fun t q => ideal_extra G P g m hk v (Y t).a q (Y t).tests.2.1.val (Y t).tests.1 (Y t).tests.2.2)
  obtain ⟨x,y,hx,hy,h⟩ := track_out G P g m hk v a hr hs hw (src_limits l Y) (end_limits l Y)
  exact ⟨_,by simpa only [one_smul,result] using hx.sub ((warp_limit l Y he).smul hy),h⟩

end Attempt

end Erdos137.Relative.Multiplex.Gather
#print axioms Erdos137.Relative.Multiplex.Gather.Attempt.out_limit
#print axioms Erdos137.Relative.Multiplex.Gather.Attempt.outZ_limit
