import Proofs.Combinatorics.GNRSStripRooted

/-!
# A crooked pair has alternating ends

Each side of a chord must contain an endpoint of a different chord.
At order two both endpoints so obtained belong to the remaining chord.
We take the first of the four endpoints in linear order as the start.
-/

noncomputable section
namespace GNRS.Strip
open SimpleGraph Bend Ear Set

variable {V : Type*} {m : ℕ} {G : SimpleGraph V} {J : Set V} {g : Fin m → V}
  {a b c d : Fin m}

/-- Keep the four points in positive cyclic order and retain the
private connected reserves of the crossing. -/
def Alternating (G : SimpleGraph V) (J : Set V) (g : Fin m → V) (a b c d : Fin m) :=
  ∃ P Q, Thread G J (Set.range g) (g a) (g c) P ∧
    Thread G J (Set.range g) (g b) (g d) Q ∧ Disjoint P Q

lemma Alternating.shift (h : Alternating G J g a b c d) : Alternating G J g b c d a := by
  obtain ⟨P,Q,p,q,r⟩ := h
  exact ⟨Q,P,q,p.symm,r.symm⟩

/-- A pair can always be listed from the first point of the actual
linear order on the ports. -/
theorem two (inj : Function.Injective g) (h : Ear.Crooked G J g 2) :
    ∃ i j k l, i < j ∧ j < k ∧ k < l ∧ Alternating G J g i j k l := by
  obtain ⟨M,U,h,two,r⟩ := h
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < M.card by omega)
  obtain ⟨a,c,ne,ep⟩ := Finset.card_eq_two.mp (h.two p hp)
  have pa : a ∈ p := by simp [ep]
  have pc : c ∈ p := by simp [ep]
  obtain ⟨b,⟨q,hq,qb⟩,abc⟩ := h.nonperipheral p hp a pa c pc ne
  obtain ⟨d,⟨s,hs,sd⟩,cda⟩ := h.nonperipheral p hp c pc a pa ne.symm
  have nqp : q ≠ p := by
    rintro rfl
    simp [ep,abc.distinct.1.symm,abc.distinct.2.1] at qb
  have nsp : s ≠ p := by
    rintro rfl
    simp [ep,cda.distinct.1.symm,cda.distinct.2.1] at sd
  have eq : s = q := by
    obtain ⟨y,ey⟩ := Finset.card_eq_one.mp (show (M.erase p).card = 1 by
      rw [Finset.card_erase_of_mem hp,two])
    have sub : ∀ x ∈ M, x ≠ p → x = y := fun x hx nx =>
      Finset.mem_singleton.mp (ey ▸ Finset.mem_erase.mpr ⟨nx,hx⟩ : x ∈ ({y} : Family m))
    exact (sub s hs nsp).trans (sub q hq nqp).symm
  subst s
  have bd : b ≠ d := fun e => abc.exclude (e ▸ cda)
  have crossed : Alternating G J g a b c d := by
    have eq := h.pair hq qb sd bd
    subst p q
    exact ⟨_,_,(r.route _ hp).thread inj ne,(r.route _ hq).thread inj bd,
      r.disjoint _ hp _ hq nqp.symm⟩
  have order : (a < b ∧ b < c ∧ c < d) ∨ (b < c ∧ c < d ∧ d < a) ∨
      (c < d ∧ d < a ∧ a < b) ∨ (d < a ∧ a < b ∧ b < c) := by
    unfold Between at abc cda
    omega
  rcases order with ⟨u,v,w⟩|⟨u,v,w⟩|⟨u,v,w⟩|⟨u,v,w⟩
  · exact ⟨_,_,_,_,u,v,w,crossed⟩
  · exact ⟨_,_,_,_,u,v,w,crossed.shift⟩
  · exact ⟨_,_,_,_,u,v,w,crossed.shift.shift⟩
  exact ⟨_,_,_,_,u,v,w,crossed.shift.shift.shift⟩

#print axioms Alternating
#print axioms Alternating.shift
#print axioms two
end GNRS.Strip
