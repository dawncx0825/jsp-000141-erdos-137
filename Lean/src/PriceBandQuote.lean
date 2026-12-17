import PriceQuoted
import PriceFactorKey

namespace Erdos137.Scalar.Frame
open Erdos137.Relative Erdos137.Shift.Band Sink Erdos137.Price
open NumberField Finset Module Erdos137.Up Sink.Cyclotomic
open scoped Classical
noncomputable section
variable {E F : Type} [Field E] [NumberField E] {M X Z r q : ℕ} [NeZero M]
  {ζ : E} {hζ : IsPrimitiveRoot ζ M} {hm : M.Prime} {hf : (X:ℝ) < M-1}
  [Field F] [NumberField F] [Algebra F E]
  [IsGalois ℚ E] [IsGalois F E] {hF : finrank ℚ F = 2}
  {Y : ℝ} {A : Gal(E/F) × Bool → Matrix (Fin 2) (Fin 2) E} {hd : ∀ j, (A j).det ≠ 0}
  {p : (family hζ hm hf hF Y A hd).Table} {Q : Boards hζ hm hf hF Y Z}
  (d : Display hζ hm hf hF Y A hd r q True p Q)
  {w k : ℕ} (hw : 2*Z ≤ k*w) {t : ℝ} (ht : (X:ℝ) ≤ t) {u : E} {hu : u^2=3}
  (P : Layout (family hζ hm hf hF Y A hd) Q r q w k t
    (mainMeter (2*(r*q)) u) (mainMeter_det hu (2*(r*q))))

set_option maxHeartbeats 2400000 in
include d hw ht in
theorem actual_quoted (l : ℕ) (σ : Gal(E/ℚ)) {v : ℝ} (hv : 1 ≤ v) :
    let C := family hζ hm hf hF Y A hd
    let act := fun i (j : C.J i) => baseEquiv hF ((C.slice i).label j)
    let n := 2*(r*q)
    let V := Erdos137.Up.entry hζ hm hf C (fun i => i.val) act Q r n w k t
    let U := exitRow hζ hm hf C (fun i => i.val) act Q r n w k t
    let S := fun i => slot (act i) X (hζ.autToPow ℚ) σ v
    ∃ (M₀ : Fin (n+1) → ℕ) (R : (Fin (n+1) → E) ≃ₗ[E] (Fin (n+1) → E)),
      (∀ j, 0 < M₀ j → ∃ i a, S i = .inl a ∧ M₀ = (markPart C (r*q) i a).q ∧
        R = (change (markPart C (r*q) i a).R (markPart C (r*q) i a).det).symm) ∧
      (∀ hx : v < X, ∃ i a, S i = .inl a ∧ a.2 = currentCell hv hx ∧
        M₀ = (markPart C (r*q) i a).q) ∧
      (X ≤ v → M₀ = 0) ∧
      quotedRoute P l (fun i => cutVal t σ v (V i)) (fun i => cutVal t σ v (U i))
        (splitCount (hu:=hu) P) R M₀ (quoteFactor (hu:=hu) P l σ hv) := by
  intro C act n V U S
  have hpos := zero_lt_one.trans_le hv
  have hr (i : Clusters hζ) (a : Fin (spanLines r n (Fintype.card (C.J i))))
      (j : Fin (6*k+3)) := read_lane_orders hζ hm (act i) (reset (Q i) t) (C.slice i).side
    (injective_action hζ hF i) (orient_action hζ hm hf hF Y A hd i) ht w k a
    (d.tags i t a).1 (d.tags i t a).2 σ hpos j
  have h0 (M₀ : Fin (n+1) → ℕ) (R : (Fin (n+1) → E) ≃ₗ[E] (Fin (n+1) → E))
      (h : ∀ j, 0 < M₀ j → ∃ i a, S i = .inl a ∧ M₀ = (markPart C (r*q) i a).q ∧
        R = (change (markPart C (r*q) i a).R (markPart C (r*q) i a).det).symm) :
      ∀ b, 0 < b → Road (actions P l) R (fun i => cutVal t σ v (V i))
        (Sum.elim M₀ (fun i => cutVal t σ v (U i))) (splitCount (hu:=hu) P) b :=
    fun b hb => road_of_slot (hu:=hu) P l b hb S (fun i => cutVal t σ v (V i))
      (fun i => cutVal t σ v (U i)) (fun i a j => (hr i a j).1)
      (fun i a j => (hr i a j).2) M₀ R (fun j hj => h j (hb.trans_le hj))
  rcases lt_or_ge v (X:ℝ) with hx | hx
  · let i := owner hζ σ
    let j : Fiber hζ hF i := ⟨(baseEquiv hF).symm σ,by rw [Equiv.apply_symm_apply]⟩
    have hj : action hζ hF i j = σ := (baseEquiv hF).apply_symm_apply σ
    let s := (j,currentCell hv hx)
    let a := markPart C (r*q) i s
    have hh : S i = .inl s :=
      slot_here _ (injective_action hζ hF i) _ (s:=s) hpos ⟨hj,inside_current hv hx⟩
    refine ⟨a.q,(change a.R a.det).symm,fun _ _ => ⟨i,s,hh,rfl,rfl⟩,
      (fun _ => ⟨i,s,hh,rfl,rfl⟩),(fun h => (hx.not_ge h).elim),
      quote_price P l S _ _ (fun i a j => (hr i a j).1) (fun i a j => (hr i a j).2)
        _ _ _ _ (road_price _ _ _ _ _ _ (h0 _ _ (fun _ _ => ⟨i,s,hh,rfl,rfl⟩)) ?_) ?main⟩
    case main =>
      intro b hb
      have he : (galIndex hζ hF).symm σ = ⟨i,j⟩ := by
        apply (galIndex hζ hF).injective
        rw [Equiv.apply_symm_apply]
        exact hj.symm
      rw [quoteFactor,dite_eq_left hx,he]
      apply one_open P l S b a hb hh _ (steps (hu:=hu) P l i s b)
      intro j hj
      refine ⟨(hζ.autToPow ℚ σ,v),?_⟩
      change Up.slot (act j) X (hζ.autToPow ℚ) σ v = _
      rw [Up.slot,dite_eq_right (show ¬ ∃ z : C.J j × Cell X, matchesSlot (act j) σ v z from ?_)]
      rintro ⟨z,hz,_⟩
      exact hj (z.1.property.symm.trans (congrArg (owner hζ) hz))
    intro m
    rw [roster_level d w k hw t ht σ hpos m,sum_eq_single i]
    · have hh := cluster_core d t i s hpos (inside_current hv hx) m
      change clusterLevel _ _ _ _ _ _ _ _ _ _ _ (action hζ hF i j) v m i = _ at hh
      rw [hj] at hh
      exact hh
    · intro b _ hb
      refine cluster_empty _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_
      rintro ⟨z,hz,_⟩
      exact hb (z.1.property.symm.trans (congrArg (owner hζ) hz))
    simp
  refine ⟨(fun _ => 0),(LinearEquiv.refl E _),(by simp),
    (fun h => (h.not_ge hx).elim),(fun _ => rfl),
    quote_price P l S _ _ (fun i a j => (hr i a j).1) (fun i a j => (hr i a j).2)
      _ _ _ _ (road_price _ _ _ _ _ _ (h0 _ _ (by simp)) ?_) ?outside⟩
  case outside =>
    intro b hb
    rw [quoteFactor,dite_eq_right (not_lt.mpr hx),one_pow]
    apply Vol.none_open _ _ _ _ _ hb
    intro j
    refine ⟨(hζ.autToPow ℚ σ,v),?_⟩
    change Up.slot (act j) X (hζ.autToPow ℚ) σ v = _
    rw [Up.slot,dite_eq_right (show ¬ ∃ z : C.J j × Cell X, matchesSlot (act j) σ v z from ?_)]
    rintro ⟨s,hs⟩
    exact (not_lt.mpr hx) (hs.bounds _ hpos).2
  intro m
  rw [roster_level d w k hw t ht σ hpos m]
  simp only [Erdos137.Up.level,Nat.not_lt_zero,ite_false,sum_const_zero]
  refine sum_eq_zero fun i _ => cluster_empty _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_
  rintro ⟨s,hs⟩
  exact (not_lt.mpr hx) (hs.bounds _ hpos).2


end
end Erdos137.Scalar.Frame
#print axioms Erdos137.Scalar.Frame.actual_quoted
