import ScalarLayer

/- Exact kernel update, including the contributions of inactive columns.
The cancellation assumption only concerns one graded piece. It permits
a truncated thickening in which ξ itself is a zero divisor. -/
namespace Erdos137.Scalar
open Matrix Finset
noncomputable section
variable {R K : Type*} [CommRing R] [CommRing K]

def total (n : ℕ) (a b c d : R) (u : Fin (n+1) → R) (i : ℕ) : R :=
  ∑ l : Fin (n+1), entry n i l.val a b c d * u l

def shifted (n h : ℕ) (ξ : R) (u : Fin (n+1) → R) (l : Fin (n+1)) : R :=
  ξ^(min h l.val)*u l

theorem row_offset (n h i : ℕ) {a b c d ξ : R} (hb : ξ ∣ b)
    (hi : h < i) (u : Fin (n+1) → R) :
    ξ^(h+1) ∣ total n a b c d (shifted n h ξ u) i ↔
    ξ^(h+1) ∣ ξ^h * ∑ l : Active n h, entry n i l.val.val a b c d * u l.val := by
  let f := fun l : Fin (n+1) => entry n i l.val a b c d * shifted n h ξ u l
  have hv : ξ^(h+1) ∣ ∑ l : {l : Fin (n+1) // ¬h < l.val}, f l.val := by
    apply dvd_sum
    intro l _
    unfold f shifted
    rw [← mul_assoc]
    exact dvd_mul_of_dvd_left (vanished_column n i _ h hb (not_lt.mp l.property) hi) _
  have he : (∑ l : Active n h, f l.val) =
      ξ^h * ∑ l : Active n h, entry n i l.val.val a b c d * u l.val := by
    rw [mul_sum]
    refine sum_congr rfl fun l _ => ?_
    unfold f shifted
    rw [min_eq_left l.property.le,mul_left_comm]
  change ξ^(h+1) ∣ ∑ l, f l ↔ _
  rw [← Fintype.sum_subtype_add_sum_subtype (fun l : Fin (n+1) => h < l.val) f,
    dvd_add_left hv,he]

theorem offset_kernel [NoZeroDivisors K] (n h : ℕ) {a b c d ξ : R}
    (θ : R →+* K) (hker : ∀ x, θ x = 0 ↔ ξ ∣ x)
    (hreg : ∀ x, ξ^(h+1) ∣ ξ^h*x → ξ ∣ x)
    (ha : θ a ≠ 0) (hb : ξ ∣ b) (hd : θ d ≠ 0) (u : Fin (n+1) → R) :
    (∀ i : Active n h, ξ^(h+1) ∣ total n a b c d (shifted n h ξ u) i.val.val) ↔
      ∀ i : Fin (n+1), h < i.val → ξ ∣ u i := by
  have hc (x : R) : ξ^(h+1) ∣ ξ^h*x ↔ θ x = 0 := by
    rw [hker]
    exact ⟨hreg _,fun hx => by rw [pow_succ]; exact mul_dvd_mul dvd_rfl hx⟩
  rw [← layer_kernel (c:=c) n h θ hker ha hd u,funext_iff]
  apply forall_congr'
  intro i
  rw [row_offset n h _ hb i.property,hc,map_sum]
  simp only [map_mul,entry_map,(hker _).mpr hb,layer,mulVec,dotProduct,of_apply,Pi.zero_apply]

theorem shifted_succ (n h : ℕ) (ξ : R) (u : Fin (n+1) → R)
    (hu : ∀ i : Fin (n+1), h < i.val → ξ ∣ u i) :
    ∃ v : Fin (n+1) → R, shifted n h ξ u = shifted n (h+1) ξ v := by
  have ht (i : Fin (n+1)) : ∃ x, shifted n h ξ u i = ξ^(min (h+1) i.val)*x := by
    by_cases hi : h < i.val
    · obtain ⟨x,hx⟩ := hu i hi
      refine ⟨x,?_⟩
      rw [shifted,min_eq_left hi.le,min_eq_left hi,pow_succ,hx,mul_assoc]
    · exact ⟨u i,by rw [shifted,min_eq_right (by omega),min_eq_right (by omega)]⟩
  choose v hv using ht
  exact ⟨v, funext hv⟩

/-- The kernel of all the monomial requests at one pivot is the diagonal
update by ξ^i, including the case of a truncated coefficient algebra. -/
theorem full_kernel [NoZeroDivisors K] (n : ℕ) {a b c d ξ : R}
    (θ : R →+* K) (hker : ∀ x, θ x = 0 ↔ ξ ∣ x)
    (hreg : ∀ h < n, ∀ x, ξ^(h+1) ∣ ξ^h*x → ξ ∣ x)
    (ha : θ a ≠ 0) (hb : ξ ∣ b) (hd : θ d ≠ 0) (u : Fin (n+1) → R) :
    (∀ i : Fin (n+1), ξ^i.val ∣ total n a b c d u i.val) ↔
      ∀ i : Fin (n+1), ξ^i.val ∣ u i := by
  constructor
  · intro hu
    have step (h : ℕ) (hh : h ≤ n) : ∃ v, u = shifted n h ξ v := by
      induction h with
      | zero => exact ⟨u,by ext; simp [shifted]⟩
      | succ h ih =>
        obtain ⟨v,hv⟩ := ih (by omega)
        have hu' : ∀ i : Active n h, ξ^(h+1) ∣
            total n a b c d (shifted n h ξ v) i.val.val := by
          intro i
          rw [← hv]
          exact (pow_dvd_pow _ i.property).trans (hu i.val)
        obtain ⟨w,hw⟩ := shifted_succ n h ξ v
          ((offset_kernel n h θ hker (hreg h hh) ha hb hd v).mp hu')
        exact ⟨w,hv.trans hw⟩
    obtain ⟨v,hv⟩ := step n le_rfl
    intro i
    rw [hv,shifted,min_eq_right (Nat.le_of_lt_succ i.isLt)]
    exact dvd_mul_right _ _
  · intro hu i
    apply dvd_sum
    intro l _
    apply (pow_dvd_pow ξ (by omega : i.val ≤ i.val-l.val+l.val)).trans
    rw [pow_add]
    exact mul_dvd_mul (entry_dvd n _ _ hb) (hu l)

end
end Erdos137.Scalar
