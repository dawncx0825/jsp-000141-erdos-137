import ScalarFrameColdUnit
import OAI.NumberTheory.Beal.ProbeCalculus.Residue

/- Actual marker propagation for one factor of a tensor product. The
linear map includes the chosen rows in all the other factors. -/
namespace Erdos137.Scalar.Frame.Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Erdos137.Price
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset
open scoped Classical
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {c : Cut}
  {W : World L} {K α : Type} [Field K] [NumberField K]
  {p : Nat.Primes} {b : Budget p} {P : Prism p K}
  (T : Jets.Frame L P b) {s : Jets.Slot p K} {g : Strip b}
  (Φ : (α → 𝓞 K) →ₗ[𝓞 K] (W.Val (fun _ => 𝓞 K)))

def actual (W : World L) (c : Cut) (s : Jets.Slot p K) (g : Strip b) (j : ℕ)
    (x : W.Val (fun _ => 𝓞 K)) :=
  W.Supplies c ((T.jet c.J s j g).pull T.lit) (fun i w => modO _ (x i w))

theorem actual_span {j : ℕ} {S : Set (α → 𝓞 K)}
    (hS : ∀ x ∈ S, actual T W c s g j (Φ x))
    {x y z : α → 𝓞 K} (hx : x ∈ Submodule.span (𝓞 K) S)
    (he : y = x + (p.val:𝓞 K)^b.n • z) : actual T W c s g j (Φ y) := by
  let Q := ((T.jet c.J s j g).pull T.lit).raw.focus c.I 0
  have hs : Q.ScalarStable := by
    refine Probe.ScalarStable.focus ?_ c.le
    intro a
    exact (T.stable_jet _ _ _ _).pull T.literal (fun _ => a)
  have hh : W.HasResidue Q (Φ x) := by
    clear he
    induction hx using Submodule.span_induction with
    | mem x hx => exact hS x hx
    | zero => rw [map_zero]; exact World.hasResidue_zero
    | add a c _ _ ha hc => rw [map_add]; exact ha.add hc
    | smul a x _ hx => rw [map_smul]; exact hx.smul hs a
  have hz : modO (p.val^b.n) ((p.val:𝓞 K)^b.n) = 0 := modO_eq_zero.mpr (by rw [Nat.cast_pow])
  unfold actual
  simpa only [World.Supplies,World.HasResidue,Q,he,map_add,map_smul,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul,map_mul,hz,zero_mul,add_zero] using hh

theorem actual_transmit [DecidableEq α]
    {n N : ℕ} (R : Fin n → α → 𝓞 K) (q : α → ℕ) (i : Fin n)
    (hs : s.1 ≤ b.shifts) (hj : 2*N ≤ b.n)
    {t : ℝ} (ht : 0 ≤ t) (hg : g.Ceil t)
    (hp : ∀ j < i, W.HasTapMod c t 0 (Φ (R j)))
    (hm : ∀ a, 0 < q a → 2*q a ≤ b.n ∧ actual T W c s g (q a) (Φ (Pi.single a 1)))
    {k : ℕ} (hk : 0 < k) (hk' : k ≤ N)
    (h : ∃ x ∈ Submodule.span (𝓞 K) (selectors K q k ∪ initial R i.val),
      ∃ z : α → 𝓞 K, R i = x + (p.val:𝓞 K)^b.n • z) :
    actual T W c s g k (Φ (R i)) := by
  obtain ⟨x,hx,z,he⟩ := h
  refine actual_span T Φ ?_ hx he
  rintro _ (⟨a,rfl⟩|⟨j,hj',rfl⟩)
  · obtain ⟨h₁,h₂⟩ := hm a.val (hk.trans_le a.property)
    exact World.Supplies.mono h₂ (pull_mono T.lit (jet_order T c.J hs h₁ a.property g))
  exact (hp j hj').hasResidue_exact ((T.ceil_jet c.J s k hg).pull ht T.lit)

end
end Erdos137.Scalar.Frame.Polar
