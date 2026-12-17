import OAI.NumberTheory.Beal.JetBounds.Aligned

/- Higher-order versions of the jet identities in OpenAI math d8a83e95,
OAI/NumberTheory/Beal/JetBounds/{Jet,Aligned}.lean (Apache 2.0).
The ambient precision b.n now controls the permissible multiplicities. -/
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {b : Budget p} {P : Prism p K}
  (T : Frame L P b) (I : Sector) {s : Jets.Slot p K} {j : ℕ} {g : Strip b} {D : Band}

theorem jet_ker (hs : s.1 ≤ b.shifts) (hj : 2*j ≤ b.n) (g : Strip b) :
    T.jet I s j g = T.C.ker (P.eta s ^ j) (T.F I g) := by
  rw [Frame.jet,Frame.block,← Coeff.star_mul]
  exact ((T.full I hs g).ker_factor hj (by rw [← mul_pow,P.coeta_mul])).symm

theorem jet_kill (hs : s.1 ≤ b.shifts) (hj : 2*j ≤ b.n) (g : Strip b) :
    T.C.star (P.eta s ^ j) (T.jet I s j g) = ⊥ := by
  rw [jet_ker T I hs hj,Coeff.kill_ker]

theorem jet_cancel (s : Jets.Slot p K) (hj : j+1 ≤ b.n) (g : Strip b) :
    T.C.star (P.eta s) (T.jet I s (j+1) g) = T.jet I s j g := by
  rw [Frame.jet,← Coeff.star_mul,pow_succ,mul_assoc,P.coeta_mul,mul_comm,Coeff.star_mul,
    Frame.block,← T.C.star_mul (P.xi s.1 ^ (b.n-(j+1))) (P.xi s.1),← pow_succ,show b.n-(j+1)+1 = b.n-j by omega]
  rfl

theorem jet_incl (hs : s.1 ≤ b.shifts) (hj : 2*(j+1) ≤ b.n) (g : Strip b) :
    T.jet I s 1 g ≤ T.jet I s (j+1) g := by
  rw [T.one_eq_ker I hs,jet_ker T I hs hj]
  exact T.C.ker_dvd (dvd_pow_self _ (Nat.succ_ne_zero j)) _

theorem jet_cap (hs : s.1 ≤ b.shifts) (hj : 2*j ≤ b.n) (g : Strip b) :
    (T.jet I s j g).cap = j * g.area := by
  induction j with
  | zero => simp [T.jet_zero I hs]
  | succ j ih =>
    have h := jet_incl T I hs hj g
    rw [T.one_eq_ker I hs] at h
    rw [← T.C.cap_add (P.eta s),T.C.ker_interval h (T.jet_le I s (j+1) g),
      ← T.one_eq_ker I hs,T.cap_one I hs,jet_cancel T I s (by omega) g,ih (by omega),
      Nat.cast_succ,add_mul,one_mul]

theorem jet_star_ge (hs : s.1 ≤ b.shifts) (hj : 2*j ≤ b.n)
    {a : P.R} (ha : P.ev s a ≠ 0) (g : Strip b) :
    j * (g.tilt (P.w s a)).area ≤ (T.C.star a (T.jet I s j g)).cap := by
  induction j with
  | zero => simpa only [Nat.cast_zero,zero_mul] using cap_nonneg _
  | succ j ih =>
    rw [Nat.cast_succ,add_mul,one_mul,← T.C.cap_add (P.eta s),Coeff.star_swap,
      jet_cancel T I s (by omega) g]
    refine add_le_add (ih (by omega)) ?_
    rw [← T.cap_one I hs,← T.one_scalar I hs ha]
    refine cap_mono (T.C.le_ker.mpr ⟨T.C.star_mono _ (jet_incl T I hs hj g),?_⟩)
    rw [Coeff.star_swap,T.kill_one I hs,Coeff.star_bot]

theorem jet_loss_le (hs : s.1 ≤ b.shifts) (hj : 2*j ≤ b.n)
    {a : P.R} (ha : P.ev s a ≠ 0) (hg : g.On D) :
    T.C.loss a (T.jet I s j g) ≤ D.width * (j * P.w s a) := by
  rw [Coeff.loss,jet_cap T I hs hj]
  refine (sub_le_sub_left (jet_star_ge T I hs hj ha g) _).trans ?_
  rw [← mul_sub,mul_comm D.width,mul_assoc]
  exact mul_le_mul_of_nonneg_left (Strip.area_sub_tilt_le hg (P.w_nonneg ..))
    (Nat.cast_nonneg _)

end
end Erdos137.Price
#print axioms Erdos137.Price.jet_loss_le
