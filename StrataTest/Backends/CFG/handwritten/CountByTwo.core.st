program Core;

// Wrong for odd n. The shortest failing run takes the loop twice, as n is at least 3.
procedure CountByTwo(n : int, out y : int)
spec {
  requires int.ge(n, 3);
  ensures [reached]: (y == n);
}
{
  y := 0;
  while (int.lt(y, n))
    invariant [nonneg]: int.ge(y, 0)
  {
    y := int.add(y, 2);
  }
};
