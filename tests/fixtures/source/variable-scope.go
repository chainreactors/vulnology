package receipts

func Charge(paid bool, quote int) int {
	subtotal := quote
	due := quote
	if paid {
		return subtotal + due
	}
	return due
}
