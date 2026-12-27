import Proofs.Combinatorics.GNRSChannelRingPins
import Proofs.Combinatorics.GNRSDepthReorder

/-!
# Arcs of a simple cyclic list

The rim of a wheel is cut independently by the strip, by the sectors of
the annulus and by the bars. All these pieces are arcs between named
vertices. An arc is determined by its two ends and the direction of the
rim. Hence pieces with equal ends are equal lists, and no order needs
to be compared twice.
-/

noncomputable section
namespace GNRS.Tiles
open List Disc Flat Column

variable {V : Type*} {R L M X Y A B : List V} {p q r s : V}

/-- X is the open arc of the cyclic list R from p to q. -/
def Arc (R : List V) (p : V) (X : List V) (q : V) : Prop :=
  ∃ Y, R ~r p :: (X ++ q :: Y)

theorem split_unique (nd : (X ++ q :: A).Nodup) (eq : X ++ q :: A = Y ++ q :: B) :
    X = Y ∧ A = B := by
  induction X generalizing Y with
  | nil =>
    cases Y with
    | nil => exact ⟨rfl,(List.cons.inj eq).2⟩
    | cons y Y =>
      obtain ⟨rfl,e⟩ := List.cons.inj eq
      subst e
      exact ((List.nodup_cons.mp nd).1 (by simp)).elim
  | cons x X ih =>
    cases Y with
    | nil =>
      obtain ⟨rfl,_⟩ := List.cons.inj eq
      exact ((List.nodup_cons.mp nd).1 (by simp)).elim
    | cons y Y =>
      obtain ⟨rfl,e⟩ := List.cons.inj eq
      obtain ⟨rfl,rfl⟩ := ih (List.nodup_cons.mp nd).2 e
      exact ⟨rfl,rfl⟩

/-- Rotations of a simple list with the same first entry are equal. -/
theorem rotated_cons (nd : (p :: A).Nodup) (h : (p :: A) ~r (p :: B)) : A = B := by
  obtain ⟨n,k,e⟩ := List.isRotated_iff_mod.mp h
  rcases Nat.eq_zero_or_pos n with rfl|pos
  · simpa using e
  rw [List.rotate_eq_drop_append_take k] at e
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  simp only [List.drop_succ_cons,List.take_succ_cons] at e
  cases t : A.drop n with
  | nil =>
    rw [t] at e
    have take : A.take n = A := by
      have := congrArg (A.take n ++ ·) t
      simpa using this.symm
    simpa [take] using e
  | cons x X =>
    rw [t] at e
    have eq : x = p := (List.cons.inj e).1
    have m : x ∈ A := List.mem_of_mem_drop (t ▸ List.mem_cons_self)
    exact ((List.nodup_cons.mp nd).1 (eq ▸ m)).elim

namespace Arc

theorem of_rot (h : Arc R p X q) (e : R ~r L) : Arc L p X q := by
  obtain ⟨Y,h⟩ := h
  exact ⟨Y,e.symm.trans h⟩

theorem unique (nd : R.Nodup) (h : Arc R p X q) (k : Arc R p Y q) : X = Y := by
  obtain ⟨A,h⟩ := h
  obtain ⟨B,k⟩ := k
  have u := h.nodup_iff.mp nd
  exact (split_unique (List.nodup_cons.mp u).2 (rotated_cons u (h.symm.trans k))).1

theorem reverse (h : Arc R p X q) : Arc R.reverse q X.reverse p := by
  obtain ⟨Y,h⟩ := h
  refine ⟨Y.reverse,h.reverse.trans ?_⟩
  have e : (p :: (X ++ q :: Y)).reverse = Y.reverse ++ (q :: (X.reverse ++ [p])) := by simp
  rw [e]
  simpa using (List.isRotated_append (l := Y.reverse) (l' := q :: (X.reverse ++ [p])))

/-- Two consecutive arcs, if the second one stops before p. -/
theorem parts (h : Arc R p (X ++ r :: Y) q) : Arc R p X r ∧ Arc R r Y q := by
  obtain ⟨Z,h⟩ := h
  refine ⟨⟨Y ++ q :: Z,by simpa using h⟩,Z ++ p :: X,h.trans ?_⟩
  have := List.isRotated_append (l := p :: X) (l' := r :: (Y ++ q :: Z))
  simpa using this

theorem two (h : R ~r Depth.Strip.two p X q Y) : Arc R p X q ∧ Arc R q Y p := by
  refine ⟨⟨Y,h⟩,X,h.trans ?_⟩
  have := List.isRotated_append (l := p :: X) (l' := q :: Y)
  simpa [Depth.Strip.two] using this

theorem four {a b c d : V} {U W O N : List V} (h : R ~r Depth.Strip.four a U b W c O d N) :
    Arc R a U b ∧ Arc R b W c ∧ Arc R c O d ∧ Arc R d N a := by
  have one : Arc R a U b ∧ Arc R b (W ++ c :: (O ++ d :: N)) a := by
    apply Arc.two
    simpa [Depth.Strip.two,Depth.Strip.four] using h
  have x := one.2.parts
  have y := x.2.parts
  exact ⟨one.1,x.1,y.1,y.2⟩

end Arc

/-- Three entries of a simple list cannot be met in both directions. -/
theorem turn_once (nd : L.Nodup) (rot : L ~r M) (x : [p,q,r] <+ L) (y : [r,q,p] <+ M) :
    False := by
  obtain ⟨n,k,rfl⟩ := List.isRotated_iff_mod.mp rot
  rw [List.rotate_eq_drop_append_take k] at y
  have e : L = L.take n ++ L.drop n := (List.take_append_drop n L).symm
  generalize L.take n = A at e y
  generalize L.drop n = B at e y
  subst e
  have pair {u v : V} {l : List V} (nd : l.Nodup) (a : [u,v] <+ l) (b : [v,u] <+ l) : False := by
    obtain ⟨C,F,rfl⟩ := List.append_of_mem (a.subset (by simp : u ∈ [u,v]))
    have c : (C ++ u :: F).Nodup := nd
    have uv : u ≠ v := by
      have := a.nodup nd
      simpa using this
    have va : v ∈ F := by
      rcases List.sublist_append_iff.mp a with ⟨l₁,l₂,h,s,t⟩
      cases l₁ with
      | nil =>
        simp only [List.nil_append] at h
        subst h
        rcases List.cons_sublist_cons'.mp t with g | ⟨_,g⟩
        · exact ((List.nodup_cons.mp (List.nodup_append'.mp c).2.1).1 (g.subset (by simp))).elim
        exact g.subset (by simp)
      | cons z l =>
        have : z = u := (List.cons.inj h).1.symm
        have zc := s.subset (List.mem_cons_self : z ∈ z :: l)
        exact ((List.nodup_append'.mp c).2.2 (this ▸ zc) (by simp)).elim
    have vb : v ∈ C := by
      rcases List.sublist_append_iff.mp b with ⟨l₁,l₂,h,s,t⟩
      cases l₁ with
      | nil =>
        simp only [List.nil_append] at h
        subst h
        rcases List.cons_sublist_cons'.mp t with g | ⟨g,_⟩
        · exact ((List.nodup_cons.mp (List.nodup_append'.mp c).2.1).1 (g.subset (by simp))).elim
        exact (uv g.symm).elim
      | cons z l =>
        have : z = v := (List.cons.inj h).1.symm
        exact this ▸ s.subset (List.mem_cons_self : z ∈ z :: l)
    exact (List.nodup_append'.mp c).2.2 vb (List.mem_cons_of_mem _ va)
  have swap : (B ++ A).Nodup := (List.isRotated_append (l := A) (l' := B)).nodup_iff.mp nd
  have dis := (List.nodup_append'.mp nd).2.2
  have xs := x.subset
  have mem (z : V) (hz : z ∈ [p,q,r]) : z ∈ A ∨ z ∈ B := List.mem_append.mp (xs hz)
  -- Two of the three entries lie in the same half and keep their order there.
  have inA {u v : V} (a : [u,v] <+ A ++ B) (hu : u ∈ A) (hv : v ∈ A) : [u,v] <+ A := by
    rcases List.sublist_append_iff.mp a with ⟨l₁,l₂,h,s,t⟩
    rcases l₂ with _|⟨z,l⟩
    · simpa [h] using s
    have last : v ∈ z :: l := by
      have hl : ([u,v] : List V).getLast? = (l₁ ++ z :: l).getLast? := by rw [h]
      have : (z :: l).getLast? = some v := by simpa [List.getLast?_append] using hl.symm
      exact List.mem_of_getLast? this
    exact (dis hv (t.subset last)).elim
  have inB {u v : V} (a : [u,v] <+ A ++ B) (hu : u ∈ B) (hv : v ∈ B) : [u,v] <+ B := by
    rcases List.sublist_append_iff.mp a with ⟨l₁,l₂,h,s,t⟩
    rcases l₁ with _|⟨z,l⟩
    · simpa [h] using t
    have : z = u := (List.cons.inj h).1.symm
    exact (dis (this ▸ s.subset List.mem_cons_self) hu).elim
  have inA' {u v : V} (a : [u,v] <+ B ++ A) (hu : u ∈ A) (hv : v ∈ A) : [u,v] <+ A := by
    rcases List.sublist_append_iff.mp a with ⟨l₁,l₂,h,s,t⟩
    rcases l₁ with _|⟨z,l⟩
    · simpa [h] using t
    have : z = u := (List.cons.inj h).1.symm
    exact (dis hu (this ▸ s.subset List.mem_cons_self)).elim
  have inB' {u v : V} (a : [u,v] <+ B ++ A) (hu : u ∈ B) (hv : v ∈ B) : [u,v] <+ B := by
    rcases List.sublist_append_iff.mp a with ⟨l₁,l₂,h,s,t⟩
    rcases l₂ with _|⟨z,l⟩
    · simpa [h] using s
    have last : v ∈ z :: l := by
      have hl : ([u,v] : List V).getLast? = (l₁ ++ z :: l).getLast? := by rw [h]
      have : (z :: l).getLast? = some v := by simpa [List.getLast?_append] using hl.symm
      exact List.mem_of_getLast? this
    exact (dis (t.subset last) hv).elim
  have na := (List.nodup_append'.mp nd).1
  have nb := (List.nodup_append'.mp nd).2.1
  have same {u v : V} (a : [u,v] <+ A ++ B) (b : [v,u] <+ B ++ A)
      (h : u ∈ A ∧ v ∈ A ∨ u ∈ B ∧ v ∈ B) : False := by
    rcases h with ⟨hu,hv⟩|⟨hu,hv⟩
    · exact pair na (inA a hu hv) (inA' b hv hu)
    exact pair nb (inB a hu hv) (inB' b hv hu)
  have pq : [p,q] <+ [p,q,r] := by simp
  have qr : [q,r] <+ [p,q,r] := by simp
  have pr : [p,r] <+ [p,q,r] := by simp
  have qp : [q,p] <+ [r,q,p] := by simp
  have rq : [r,q] <+ [r,q,p] := by simp
  have rp : [r,p] <+ [r,q,p] := by simp
  rcases mem p (by simp) with hp|hp <;> rcases mem q (by simp) with hq|hq <;>
    rcases mem r (by simp) with hr|hr <;>
    first
    | exact same (pq.trans x) (qp.trans y) (.inl ⟨hp,hq⟩)
    | exact same (pq.trans x) (qp.trans y) (.inr ⟨hp,hq⟩)
    | exact same (qr.trans x) (rq.trans y) (.inl ⟨hq,hr⟩)
    | exact same (qr.trans x) (rq.trans y) (.inr ⟨hq,hr⟩)
    | exact same (pr.trans x) (rp.trans y) (.inl ⟨hp,hr⟩)
    | exact same (pr.trans x) (rp.trans y) (.inr ⟨hp,hr⟩)

/-- Three common entries in the same order fix the direction. -/
theorem same_forward (nd : R.Nodup) (h : Depth.Surface.Same R M) (e : R ~r L)
    (x : [p,q,r] <+ L) (y : [p,q,r] <+ M) : R ~r M := by
  refine h.resolve_right fun back => ?_
  refine turn_once (e.nodup_iff.mp nd) (M := M.reverse) ?_ x (by simpa using y.reverse)
  exact e.symm.trans (List.isRotated_reverse_comm_iff.mp back)

#print axioms Arc.unique
#print axioms Arc.reverse
#print axioms Arc.parts
#print axioms Arc.four
#print axioms turn_once
#print axioms same_forward
end GNRS.Tiles
