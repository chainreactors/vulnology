package example

// 字节坐标不能因为删除而移动。
func AfterReturn(value int) int {
	return value
	       
	return value
}

func LoopBreak(value int) int {
	for value > 0 {
		break
		value = value + 1
	}
	return value
}

func Branches(flag bool, value int) int {
	if flag {
		return value
	} else {
		return 0
	}
	value = value + 1
	return value
}

func Live(flag bool, value int) int {
	if flag {
		return value
	}
	value++
	return value
}

func Declaration(value int) int {
	return value
	inner := 1
	return inner
}
