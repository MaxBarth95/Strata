program Core;

// Maps and bitvectors. [stored] and [wraps] hold, [positive] fails for x = 127.
procedure Sorts(inout m : Map int (bv W8), x : bv W8)
{
  m := m[0 := bv8.add(x, bv{8}(1))];
  assert [stored]: (m[0] == bv8.add(x, bv{8}(1)));
  assert [wraps]: (bv8.sub(m[0], bv{8}(1)) == x);
  assert [positive]: bv8.sGt(m[0], x);
};
