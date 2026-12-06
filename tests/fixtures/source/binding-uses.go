package receipts

func Receipt(goods, freight int, member bool) int {
	amount := goods
	if member {
		amount = amount - 2
	}
	total := amount
	amount = freight
	if member {
		amount = 0
	}
	return total + amount
}

func Separate(goods, freight int) int {
	amount := goods
	{
		amount := freight
		if amount < 0 {
			return amount
		}
	}
	return amount
}

func Defaulted(freight int) int {
	var amount int
	amount = freight
	return amount
}
