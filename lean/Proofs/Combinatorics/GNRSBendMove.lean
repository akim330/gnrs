import Proofs.Combinatorics.GNRSBend
import Mathlib.Data.Nat.Find

/-!
# Moving a single endpoint within its gap

First place each bank cut immediately before a marked point.
Transporting the cyclic order on the marked points then moves the
cuts as well, even when the replaced endpoint was itself at a cut.
-/

namespace GNRS.Bend

variable {n : ℕ} {M N : Family n} {p q : Chord n} {a b c d s t u v w x y z : Fin n}

section Motion

/-- Each cut can be moved up to its first marked point without
changing any of the tests on old endpoints. -/
private theorem snap (nonempty : ∃ x, Marked M x) (s : Fin n) :
    ∃ b, Marked M b ∧ ∀ c d, Marked M c → Marked M d →
      (Through c s d ↔ Through c b d) := by
  classical
  let rank (x : Fin n) := if s ≤ x then x.val else n + x.val
  have ex : ∃ k, ∃ x, Marked M x ∧ rank x = k := by
    obtain ⟨x,hx⟩ := nonempty
    exact ⟨_,x,hx,rfl⟩
  obtain ⟨b,hb,minimal⟩ := Nat.find_spec ex
  have first (x : Fin n) (hx : Marked M x) : rank b ≤ rank x :=
    minimal.trans_le (Nat.find_min' ex ⟨x,hx,rfl⟩)
  refine ⟨b,hb,?_⟩
  intro c d hc hd
  have left := first c hc
  have right := first d hd
  dsimp [rank] at left right
  unfold Through Between
  split_ifs at left right <;> omega

/-- For a nonempty transaction the cuts can be represented by
marked points, so an order-preserving renaming transports both cuts. -/
theorem Transaction.marked (h : Transaction M) (nonempty : ∃ x, Marked M x) :
    ∃ s t, Marked M s ∧ Marked M t ∧ Banks M s t := by
  obtain ⟨s,t,banks⟩ := h
  obtain ⟨u,hu,left⟩ := snap nonempty s
  obtain ⟨v,hv,right⟩ := snap nonempty t
  refine ⟨u,v,hu,hv,?_⟩
  intro p hp a ha b hb ne
  have xa : Marked M a := ⟨p,hp,ha⟩
  have xb : Marked M b := ⟨p,hp,hb⟩
  unfold Split
  rw [← left a b xa xb, ← right a b xa xb]
  exact banks p hp a ha b hb ne

/-- Substitute a spare rim point for one old endpoint. -/
def moveTo (v w x : Fin n) : Fin n := if x = v then w else x

theorem moveTo_self (v w : Fin n) : moveTo v w v = w := by simp [moveTo]

theorem moveTo_ne (hw : ¬ Marked M w) (hx : Marked M x) (hy : Marked M y)
    (ne : x ≠ y) (v : Fin n) : moveTo v w x ≠ moveTo v w y := by
  have xw : x ≠ w := fun e => hw (e ▸ hx)
  have yw : y ≠ w := fun e => hw (e ▸ hy)
  unfold moveTo
  split_ifs <;> grind

/-- Moving the middle entry inside its gap cannot pass either of
the two other marked points. -/
private theorem slide_middle (h : Between a v b) (hw : ¬ Marked M w)
    (ha : Marked M a) (hb : Marked M b) (gap : Gap M v w ∨ Gap M w v) :
    Between a w b := by
  have aw : a ≠ w := fun e => hw (e ▸ ha)
  have bw : b ≠ w := fun e => hw (e ▸ hb)
  rcases gap with hg | hg
  · have ha' := hg a ha
    have hb' := hg b hb
    unfold Between at *
    omega
  have ha' := hg a ha
  have hb' := hg b hb
  unfold Between at *
  omega

theorem Between.moveTo (h : Between a x b) (hw : ¬ Marked M w)
    (ha : Marked M a) (hx : Marked M x) (hb : Marked M b)
    (gap : Gap M v w ∨ Gap M w v) :
    Between (moveTo v w a) (moveTo v w x) (moveTo v w b) := by
  by_cases av : a = v
  · subst a
    simpa [GNRS.Bend.moveTo, h.distinct.1.symm,h.distinct.2.2.symm]
      using (slide_middle h.rotate.rotate hw hb hx gap).rotate
  by_cases xv : x = v
  · subst x
    simpa [GNRS.Bend.moveTo, av,h.distinct.2.1.symm] using slide_middle h hw ha hb gap
  by_cases bv : b = v
  · subst b
    simpa [GNRS.Bend.moveTo,av,xv] using (slide_middle h.rotate hw hx ha gap).rotate.rotate
  simpa [GNRS.Bend.moveTo,av,xv,bv] using h

theorem Through.move (h : Through a s b) (hw : ¬ Marked M w)
    (ha : Marked M a) (hs : Marked M s) (hb : Marked M b)
    (gap : Gap M v w ∨ Gap M w v) :
    Through (moveTo v w a) (moveTo v w s) (moveTo v w b) := by
  rcases h with h | ⟨ne,rfl⟩
  · exact .inl (h.moveTo hw ha hs hb gap)
  exact .inr ⟨moveTo_ne hw ha hb ne v,rfl⟩

theorem Split.move (h : Split s t a b) (hw : ¬ Marked M w)
    (ha : Marked M a) (hb : Marked M b) (ne : a ≠ b)
    (hs : Marked M s) (ht : Marked M t) (gap : Gap M v w ∨ Gap M w v) :
    Split (moveTo v w s) (moveTo v w t) (moveTo v w a) (moveTo v w b) := by
  have iff (x : Fin n) (hx : Marked M x) :
      Through a x b ↔ Through (moveTo v w a) (moveTo v w x) (moveTo v w b) := by
    refine ⟨fun k => k.move hw ha hx hb gap, ?_⟩
    intro k
    by_contra absent
    have rev := (Through.reverse ne).mpr absent
    exact (Through.reverse (moveTo_ne hw ha hb ne v)).mp (rev.move hw hb hx ha gap) k
  unfold Split
  rw [← iff s hs, ← iff t ht]
  exact h

/-- Keeping `u` when replacing chord `p` by a route to port `w`
still gives a matching. -/
theorem Matching.hit (h : Matching M) (hp : p ∈ M) (hu : u ∈ p)
    (hw : ¬ Marked M w) : Matching (Insert.insert {u,w} (M.erase p)) :=
  (h.mono (Finset.erase_subset p M)).insert (h.spare hp hu)
    (fun m => hw (m.mono (Finset.erase_subset _ _)))
    (fun e => hw ⟨p,hp,e ▸ hu⟩)

/-- Relabeling sends every old mark to a new mark. -/
theorem Marked.move (h : Marked M x) (_hp : {u,v} ∈ M) (w : Fin n) :
    Marked (insert {u,w} (M.erase {u,v})) (moveTo v w x) := by
  rw [Marked.insert_iff]
  by_cases xv : x = v
  · exact .inl (by simp [moveTo,xv])
  simp only [moveTo,ite_eq_right xv]
  by_cases xu : x = u
  · exact .inl (by simp [xu])
  exact .inr (h.erase (by simp [xu,xv]))

/-- Every ordered pair of different endpoints of a new chord is
the image of such a pair on an old chord. -/
private theorem movedPair (h : Matching M) (hp : {u,v} ∈ M)
    (hq : q ∈ insert {u,w} (M.erase {u,v})) (ha : a ∈ q) (hb : b ∈ q)
    (ne : a ≠ b) : ∃ p ∈ M, ∃ x ∈ p, ∃ y ∈ p,
      x ≠ y ∧ a = moveTo v w x ∧ b = moveTo v w y := by
  rcases Finset.mem_insert.mp hq with rfl | hq
  · have uv := Finset.card_pair_eq_two_iff.mp (h.two _ hp)
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (ne rfl).elim
    · exact ⟨_,hp,_,by simp,_,by simp,uv,(ite_eq_right uv).symm,(moveTo_self _ _).symm⟩
    · exact ⟨_,hp,_,by simp,_,by simp,uv.symm,(moveTo_self _ _).symm,(ite_eq_right uv).symm⟩
    exact (ne rfl).elim
  have spare := h.spare hp (show v ∈ ({u,v} : Chord n) by simp)
  have av : a ≠ v := fun e => spare ⟨q,hq,e ▸ ha⟩
  have bv : b ≠ v := fun e => spare ⟨q,hq,e ▸ hb⟩
  exact ⟨q,(Finset.mem_erase.mp hq).2,a,ha,b,hb,ne,(ite_eq_right av).symm,(ite_eq_right bv).symm⟩

/-- The endpoint of a crooked transaction can move within its gap. -/
theorem Crooked.move (h : Crooked M) (hp : {u,v} ∈ M) (hw : ¬ Marked M w)
    (gap : Gap M v w ∨ Gap M w v) :
    Crooked (insert {u,w} (M.erase {u,v})) := by
  refine ⟨h.toMatching.hit hp (by simp) hw,?_,?_⟩
  · obtain ⟨s,t,hs,ht,banks⟩ :=
      h.transaction.marked ⟨u,_,hp,by simp⟩
    refine ⟨moveTo v w s,moveTo v w t,?_⟩
    intro q hq a ha b hb ne
    obtain ⟨p,pm,x,xp,y,yp,xy,rfl,rfl⟩ := movedPair h.toMatching hp hq ha hb ne
    exact (banks p pm x xp y yp xy).move hw ⟨p,pm,xp⟩ ⟨p,pm,yp⟩ xy hs ht gap
  intro q hq a ha b hb ne
  obtain ⟨p,pm,x,xp,y,yp,xy,rfl,rfl⟩ := movedPair h.toMatching hp hq ha hb ne
  obtain ⟨z,hz,xzy⟩ := h.nonperipheral p pm x xp y yp xy
  exact ⟨_,hz.move hp w,xzy.moveTo hw ⟨p,pm,xp⟩ hz ⟨p,pm,yp⟩ gap⟩

/-- Equivalent convenient form when the input says that no two marks
separate the old and new positions in the circular order. -/
theorem Crooked.move_of_no_alternation (h : Crooked M) (hp : {u,v} ∈ M)
    (hw : ¬ Marked M w) (clear : ∀ a b, Marked M a → Marked M b →
      Between v a w → ¬ Between w b v) :
    Crooked (insert {u,w} (M.erase {u,v})) := by
  apply h.move hp hw
  by_cases gap : Gap M v w
  · exact .inl gap
  right
  intro b hb wbv
  exact gap (fun a ha vaw => clear a b ha hb vaw wbv)

#print axioms Crooked.move
#print axioms Crooked.move_of_no_alternation

end Motion

section Reindex

variable {r : ℕ} {f : Fin n → Fin r}

/-- Reindexing a matching needs injectivity only on used ports.
Two old chords with a common image point are the same chord. -/
theorem Matching.reindex (h : Matching M)
    (inj : ∀ x y, Marked M x → Marked M y → f x = f y → x = y) :
    Matching (M.image (fun p => p.image f)) ∧
      (M.image (fun p => p.image f)).card = M.card := by
  have collide : ∀ p ∈ M, ∀ q ∈ M, ∀ z ∈ p.image f, z ∈ q.image f → p = q := by
    intro p hp q hq z hzp hzq
    obtain ⟨x,hx,ex⟩ := Finset.mem_image.mp hzp
    obtain ⟨y,hy,ey⟩ := Finset.mem_image.mp hzq
    have e := inj x y ⟨p,hp,hx⟩ ⟨q,hq,hy⟩ (ex.trans ey.symm)
    exact h.unique hp hq hx (e.symm ▸ hy)
  refine ⟨⟨?_,?_⟩,Finset.card_image_of_injOn ?_⟩
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    exact (Finset.card_image_of_injOn
      (fun x hx y hy => inj x y ⟨q,hq,hx⟩ ⟨q,hq,hy⟩)).trans (h.two _ hq)
  · intro p q hp hq z hz hy
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hq
    exact congrArg (fun p : Chord n => p.image f) (collide _ ha _ hb _ hz hy)
  intro p hp q hq eq
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < p.card by rw [h.two p hp]; decide)
  have hx' := Finset.mem_image_of_mem f hx
  change p.image f = q.image f at eq
  exact collide p hp q hq (f x) hx' (eq ▸ hx')

/-- A cyclic-order preserving renaming of just the marked positions
transports a crooked transaction to a possibly different rim size. -/
theorem Crooked.reindex (h : Crooked M) (hn : ∃ x, Marked M x)
    (inj : ∀ x y, Marked M x → Marked M y → f x = f y → x = y)
    (order : ∀ x y z, Marked M x → Marked M y → Marked M z →
      Between x y z → Between (f x) (f y) (f z)) :
    Crooked (M.image (fun p => p.image f)) ∧
      (M.image (fun p => p.image f)).card = M.card := by
  obtain ⟨matched,size⟩ := h.toMatching.reindex inj
  obtain ⟨s,t,hs,ht,banks⟩ := h.transaction.marked hn
  have keep : ∀ a x b, Marked M a → Marked M x → Marked M b →
      Through a x b → Through (f a) (f x) (f b) := by
    intro a x b ha hx hb arc
    rcases arc with arc | ⟨ne,rfl⟩
    · exact .inl (order _ _ _ ha hx hb arc)
    exact .inr ⟨fun e => ne (inj _ _ ha hb e),rfl⟩
  refine ⟨⟨matched,⟨f s,f t,?_⟩,?_⟩,size⟩
  · intro q hq u hu v hv ne
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hv
    have xy : x ≠ y := fun e => ne (congrArg f e)
    have ma : Marked M x := ⟨p,hp,hx⟩
    have mb : Marked M y := ⟨p,hp,hy⟩
    have iff (z : Fin n) (hz : Marked M z) :
        Through x z y ↔ Through (f x) (f z) (f y) := by
      refine ⟨keep x z y ma hz mb, ?_⟩
      intro k
      by_contra absent
      exact (Through.reverse ne).mp (keep y z x mb hz ma ((Through.reverse xy).mpr absent)) k
    unfold Split
    rw [← iff s hs, ← iff t ht]
    exact banks p hp x hx y hy xy
  intro q hq u hu v hv ne
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨z,hz,arc⟩ := h.nonperipheral p hp x hx y hy (fun e => ne (congrArg f e))
  refine ⟨f z,?_,order _ _ _ ⟨p,hp,hx⟩ hz ⟨p,hp,hy⟩ arc⟩
  obtain ⟨a,ha,hz⟩ := hz
  exact ⟨_, Finset.mem_image_of_mem (fun p : Chord n => p.image f) ha, Finset.mem_image_of_mem f hz⟩

#print axioms Crooked.reindex

end Reindex
end GNRS.Bend
