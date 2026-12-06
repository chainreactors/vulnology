package receipts

import "testing"

func TestReceipt(t *testing.T) {
	for _, c := range []struct{ goods, freight, retail, member int }{{14, 7, 21, 12}, {20, 3, 23, 18}} {
		if Receipt(c.goods, c.freight, false) != c.retail || Receipt(c.goods, c.freight, true) != c.member {
			t.Fatalf("unexpected receipt for %d goods and %d freight", c.goods, c.freight)
		}
		if Separate(c.goods, c.freight) != c.goods || Separate(c.goods, -c.freight) != -c.freight {
			t.Fatal("inner and outer amount bindings did not retain their values")
		}
		if Defaulted(c.freight) != c.freight {
			t.Fatal("expected the explicitly assigned freight")
		}
	}
}
