package example

// 声明身份与 UTF-8 字节位置。
func Overwritten(flag bool) int {
	value := 1
	if flag {
		value = 2
	} else {
		value = 3
	}
	return value
}

func ReadOnOneBranch(flag bool) int {
	value := 1
	if flag {
		return value
	}
	value = 2
	return value
}

func SelfRead() int {
	value := 1
	value = value + 1
	return value
}

func Shadow() int {
	value := 1
	{
		value := 2
		_ = value
	}
	value = 3
	return value
}

func LoopKilled(flag bool) int {
	value := 1
	for flag {
		value = 2
		flag = false
	}
	value = 3
	return value
}

func LoopReads() int {
	value := 0
	for value < 2 {
		value++
	}
	return value
}

func Parallel() int {
	left, right := 1, 2
	left, right = right, left
	return left + right
}

func ScopeExit() int {
	value := 1
	_ = value
	value = 2
	return 0
}
