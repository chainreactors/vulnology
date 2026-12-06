package palette

import (
	"sync"
	"sync/atomic"
)

type tag struct{ text string }

type cell struct {
	slot atomic.Pointer[tag]
	gate sync.Locker
}

func (c *cell) lookup(label string) *tag {
	if found := c.slot.Load(); found != nil {
		return found
	}
	c.gate.Lock()
	defer c.gate.Unlock()
	if found := c.slot.Load(); found != nil {
		return found
	}
	made := &tag{text: label}
	c.slot.Store(made)
	return made
}
