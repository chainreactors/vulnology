package sampling

import "math/rand"

func choose(active bool, seed int64, publish func(int)) {
	if active {
		generator := rand.New(rand.NewSource(seed))
		publish(generator.Intn(8))
	}
}
