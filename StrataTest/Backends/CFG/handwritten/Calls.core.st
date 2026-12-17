program Core;

procedure Double(n : int, out result : int)
spec {
  ensures [double_correct]: (result == int.mul(n, 2));
};

procedure Bigger(n : int, out result : int)
spec {
  ensures [bigger]: int.gt(result, n);
};

// Correct: the contract of Double is strong enough.
procedure Strong(x : int, out y : int)
spec {
  ensures [four]: (y == int.mul(x, 4));
}
{
  call Double(x, out y);
  call Double(y, out y);
};

// Not provable: the contract of Bigger allows other results than x + 1.
procedure Weak(x : int, out y : int)
spec {
  ensures [next]: (y == int.add(x, 1));
}
{
  call Bigger(x, out y);
};
